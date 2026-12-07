"""Replay the old corner failures, exact reinsertions, and frozen-core controls."""

import json
import random
from fractions import Fraction as F
from itertools import product

from nine_carrier import HERE
from carriers import EDGES as OLD_EDGES, FRAME, LABELS as OLD_LABELS, blocks_for_digit, neighbors
from build_certificates import CORNERS, homogeneous
from glue import affine_transport, at, contact, generic_join
from verify import CERTIFICATES, full_lines, literal_hypergraph, require, split_options, verify_intersections
from chord_windows import Window, interior_possible, middle_at, parameters, remote_choices, solve


def affine_line(row):
    a, b, c = row
    return ((F(0), F(-c, b)) if b else (F(-c, a), F(0))), (b, -a)


def intersection(lines, i, j):
    line = lines[i]
    return at(line, contact(line, lines[j])[0])


def normal_frame(lines, chart):
    x, y, z = chart
    source = [intersection(lines, i, j) for i, j in ((x, y), (x, z), (y, z))]
    forward = affine_transport(source, CORNERS)
    reverse = affine_transport(CORNERS, source)
    return {i: forward(line) for i, line in lines.items()}, forward, reverse


def classify(value, window):
    if window.contains(value):
        return "interior", F(0)
    for bound, side in ((window.lower, -1), (window.upper, 1)):
        if bound is not None and side*(value-bound) >= 0:
            gap = side*(value-bound)
            return ("outside-closure" if gap else "endpoint"), gap
    raise ValueError("inconsistent contact window")


def contact_windows(core, adjacency, code, support, newcomers, vertical=False, labels=OLD_LABELS):
    """All intervals induced by the ordered blocks and surviving marks."""
    digit = code[labels.index(support)]
    blocks = blocks_for_digit(adjacency[support], digit)
    for low, high in (blocks, blocks[::-1]):
        low_marks = {i: intersection(core, support, i)[int(vertical)] for i in low if i in core}
        high_marks = {i: intersection(core, support, i)[int(vertical)] for i in high if i in core}
        boundary = (max(low_marks.values(), default=None), min(high_marks.values(), default=None))
        if None not in boundary and boundary[0] >= boundary[1]:
            continue
        windows = [Window(upper=boundary[1]) if i in low else Window(lower=boundary[0])
                   for i in newcomers]
        order = None
        if len(newcomers) == 2:
            a, d = newcomers
            if a in low and d in high:
                order = -1
            elif a in high and d in low:
                order = 1
        yield windows, order


def splice(core, pair, chart, windows, singles, order, positions):
    """Make the solved contacts generic, preserving every marked core point."""
    p, q = pair
    x, y, z = chart
    a, d, b, c = positions
    candidate = {p: ((a, 0), (-a, b)), q: ((d, 0), (c-d, 1-c))}

    def valid(moving):
        lines = {**core, **moving}
        try:
            a = intersection(lines, p, x)[0]
            d = intersection(lines, q, x)[0]
            b = intersection(lines, p, y)[1]
            c = intersection(lines, q, z)[0]
            if not all(w.contains(v) for w, v in zip(windows, (a, d, b, c))):
                return False
            if order is not None and order*(a-d) <= 0:
                return False
            return all(middle_at(t) != single for t, single in
                       zip(parameters(a, d, b, c), singles))
        except (ZeroDivisionError, ValueError):
            return False

    return generic_join(core, candidate, valid)


def pair_singles(adjacency, code, pair, chart, labels=OLD_LABELS):
    singles = []
    for i, other, remote in ((pair[0], pair[1], chart[1]), (pair[1], pair[0], chart[2])):
        neighbor = adjacency[i][code[labels.index(i)]]
        singles.append({chart[0]: "common", remote: "remote", other: "mutual"}[neighbor])
    return tuple(singles)


def fixed_core_problem(lines, edges, code, pair, chart, labels=OLD_LABELS):
    adjacency = neighbors(edges, labels)
    core, _, reverse = normal_frame({i: affine_line(v) for i, v in lines.items() if i not in pair}, chart)
    p, q = pair
    x, y, z = chart
    available = product(contact_windows(core, adjacency, code, x, (p, q), labels=labels),
                        contact_windows(core, adjacency, code, y, (p,), vertical=True, labels=labels),
                        contact_windows(core, adjacency, code, z, (q,), labels=labels))
    for ((A, D), order), ((B,), _), ((C,), _) in available:
        singles = pair_singles(adjacency, code, pair, chart, labels)
        yield core, reverse, (A, D, B, C), singles, order


def reinsert(lines, edges, code, pair, chart, labels=OLD_LABELS):
    branches = []
    for core, reverse, windows, singles, order in fixed_core_problem(lines, edges, code, pair, chart, labels):
        solution = solve(*windows, *singles, order)
        branches.append((windows, singles, order, solution))
        if solution is not None:
            generic = splice(core, pair, chart, windows, singles, order, solution)
            restored = {i: homogeneous(reverse(line)) for i, line in generic.items()}
            require(all(restored[i] == lines[i] for i in core), "an existing support moved")
            points, segments = literal_hypergraph(restored, edges, code, labels)
            require((len(points), len(segments)) == (len(edges)+2*len(labels), 2*len(labels)),
                    "invalid exact reinsertion")
            return branches, restored
    return branches, None


def window_row(window, corner):
    status, gap = classify(corner, window)
    return {"interval": [None if t is None else str(t) for t in (window.lower, window.upper)],
            "corner": corner, "status": status, "distance_to_closure": str(gap)}


def one_sided_corner(lines, edges, code):
    from flat_pair import insert_pair

    core, reverse, windows, singles, order = next(fixed_core_problem(
        lines, edges, code, "RS", "UXZ"))
    require(singles == ("mutual",)*2 and order is None, "incorrect one-sided control")
    chart = {"U": "X", "X": "Y", "Z": "Z"}
    rename = {i: chart.get(i, i.lower()) for i in core}
    normal = {rename[i]: line for i, line in core.items()}
    placed, values = insert_pair(normal, *((w.lower, w.upper) for w in windows), 2, 2)
    inverse_labels = {**{v: i for i, v in rename.items()}, "P": "R", "Q": "S"}
    placed = {inverse_labels[i]: homogeneous(reverse(line)) for i, line in placed.items()}
    literal_hypergraph(placed, edges, code)
    return {"a_d_r_tau_b_c": list(map(str, values))}


def old_case(case, records):
    edges = OLD_EDGES[case]
    adjacency = neighbors(edges)
    sets = {"PQ": "XYZ", "RS": "UYZ" if case == "XZ" else "UXZ"}
    desired = (0,)*8
    numbered = ((index, full_lines(payload)) for index, payload in enumerate(records["layouts"]))
    exact_controls = {}
    for index, lines in numbered:
        crossings = verify_intersections(lines)
        choices = split_options(lines, crossings, adjacency)
        if not all(d in opts for d, opts in zip(desired, choices)):
            continue
        for pair, chart in sets.items():
            problems = list(fixed_core_problem(lines, edges, desired, pair, chart))
            require(problems, "saved certificate has no surviving block orientation")
            # The watched remote retains a mark at the old corner.
            watched = 2 if pair == "PQ" else 3
            corner = 0 if pair == "PQ" else 1
            row = window_row(problems[0][2][watched], corner)
            require(row["status"] != "interior", "blocks do not separate the watched corner")
            key = (pair, row["status"])
            if key in exact_controls:
                continue
            branches, restored = reinsert(lines, edges, desired, pair, chart)
            require(restored is not None, "a formerly realized prescription was lost")
            windows, singles, order, chosen = branches[-1]
            exact_controls[key] = {
                "bank_index": index, "prescription": "00000000", "blocked_corner": row,
                "other_remote": window_row(windows[5-watched], 1-corner),
                "singletons": list(singles), "anchor_order": order,
                "solver_positions": list(map(str, chosen)), "restored_lines": restored,
            }
            if case == "YZ" and pair == "RS" and row["status"] == "endpoint":
                exact_controls[key]["one_sided_near_line"] = one_sided_corner(lines, edges, desired)
        if len(exact_controls) == 4:
            break
    require({pair for pair, _ in exact_controls} == set(sets), "missing a watched pair")
    return {pair: {kind: row for (p, kind), row in exact_controls.items() if p == pair}
            for pair in sets}


def test_interior():
    rng = random.Random(2026120610)
    lattice = [F(i, 12) for i in range(13)]
    singleton = (None, "common", "remote", "mutual")
    comparisons = feasible = 0
    for _ in range(160):
        windows = [Window(*sorted(rng.sample(lattice, 2))) for _ in range(4)]
        for p, q, order in product(singleton, singleton, (None, -1, 1)):
            expected = interior_possible(*windows, p, q, order)
            found = solve(*windows, p, q, order) is not None
            require(found == expected, f"interior cross-check failed: {windows}, {p}, {q}, {order}")
            feasible += found
            comparisons += 1
    return {"seed": 2026120610, "window_configurations": 160, "decisions": comparisons,
            "feasible": feasible, "infeasible": comparisons-feasible}


def test_general():
    rng = random.Random(2026120611)
    comparisons = projected = 0
    for _ in range(250):
        a, d, b, c = (F(rng.randrange(-20, 31), 11) for _ in range(4))
        if a == d or b == 0 or c == 1:
            continue
        try:
            t, u = contact(((a, 0), (-a, b)), ((d, 0), (c-d, 1-c)))
            p, q = middle_at(t), middle_at(u)
        except (ValueError, ZeroDivisionError):
            continue
        widths = [F(rng.randint(1, 4), 100) for _ in range(4)]
        windows = [Window(v-delta, v+delta) for v, delta in zip((a, d, b, c), widths)]
        ps, qs = (rng.choice([i for i in (None, "common", "remote", "mutual") if i != bad])
                  for bad in (p, q))
        order = -1 if a < d else 1
        require(solve(*windows, ps, qs, order) is not None,
                "discarded a direct exact exterior witness")
        if comparisons < 60:
            for port, val in (("b", b), ("c", c)):
                require(any(w.contains(val) for w in remote_choices(*windows, ps, qs, order, port)),
                        "discarded a direct exact remote projection")
                projected += 1
        comparisons += 1
    return {"seed": 2026120611, "explicit_witness_decisions": comparisons,
            "explicit_remote_projection_checks": projected}


def frozen_ratio():
    A, D = Window(F(1, 5), F(1, 4)), Window(F(3, 5), F(2, 3))
    B, low, high = Window(F(3, 4), F(4, 5)), Window(F(1, 5), F(1, 4)), Window(F(3, 5), F(2, 3))
    low_gap = B.lower*(D.lower-low.upper) - A.upper*(1-low.lower)
    high_gap = A.lower*(1-high.upper) - B.upper*max(F(0), D.upper-high.lower)
    require(low_gap > 0 and high_gap > 0, "controls do not force opposite determinant signs")
    require(solve(A, D, B, low, "common", "common") is not None,
            "the low interval should admit two common singletons")
    require(solve(A, D, B, high, "common", "common") is None,
            "the high interval must exclude a common singleton")
    require(solve(A, D, B, high, "remote", "remote") is not None,
            "the high interval should admit two remote singletons")
    return {"windows": {"a": list(map(str, (A.lower, A.upper))), "d": list(map(str, (D.lower, D.upper))),
                        "b": list(map(str, (B.lower, B.upper))),
                        "low_c": list(map(str, (low.lower, low.upper))),
                        "high_c": list(map(str, (high.lower, high.upper)))},
            "low_determinant_at_most": str(-low_gap), "high_determinant_at_least": str(high_gap)}


def port_dependence():
    A, D = Window(F(1, 5), F(1, 4)), Window(F(2, 3), F(3, 4))
    b_restriction, c_restriction = Window(F(1, 3), F(2, 5)), Window(F(1, 2), F(3, 5))
    interior = Window(F(0), F(1))
    settings = ("common", "common", -1)
    b = solve(A, D, b_restriction, interior, *settings)
    c = solve(A, D, interior, c_restriction, *settings)
    require(b is not None and c is not None, "one restriction must be attainable at a time")
    require(not interior_possible(A, D, b_restriction, c_restriction, *settings)
            and solve(A, D, b_restriction, c_restriction, *settings) is None,
            "false independence of the two remote ports")
    return {"b_only_witness": list(map(str, b)), "c_only_witness": list(map(str, c)),
            "required_b_upper": "2/5", "joint_threshold_at_least": "2/5"}


def generic_reconstruction_control():
    # An unguarded midpoint reconstruction chooses a=0,d=1 in this chamber.
    windows = Window(), Window(), Window(lower=F(0)), Window(upper=F(0))
    proposal = solve(*windows)
    require(proposal is not None and all(x not in (0, 1) for x in proposal[:2]),
            "reconstruction must avoid coinciding with a remote support")
    fixed = {i: affine_line(row) for i, row in FRAME.items()}
    laid = splice(fixed, "PQ", "XYZ", windows, (None, None), None, proposal)
    verify_intersections({i: homogeneous(line) for i, line in laid.items()})
    return list(map(str, proposal))


if __name__ == "__main__":
    old = json.loads(CERTIFICATES.read_text())
    print(json.dumps({"old_controls": {case: old_case(case, bank) for case, bank in old.items()},
                      "interior_crosscheck": test_interior(), "exterior_witness_crosscheck": test_general(),
                      "frozen_ratio": frozen_ratio(), "two_port_dependence": port_dependence(),
                      "generic_reconstruction_control": generic_reconstruction_control()},
                     indent=2))
