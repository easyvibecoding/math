"""Rebuild and verify all four rational witnesses for the joint bridges."""

import json
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from replay import (ADD_ON_LINES, geometry, neighbors, parameters, read_fixture, require,
                    retain_and_extend, verify_intersections)


QS_ONLY = {
    "X": (1, 1, -1), "W": (2, 50, -1), "Y": (1, 0, 0), "Z": (0, 1, 0),
    "P": (155, -70, 7), "Q": (800, -405, -318), "R": (385, -1875, 3),
    "S": (200, -250, -79), "A": (-238, -2, 61), "B": (-258, -3, 173),
    "C": (-12750, -125, 1277), "D": (15200, -200, -5699), "E": (-83000, -1000, 1),
    "F": (-90, -10, 9), "G": (780, -10, -39), "H": (-495, -5, 396),
}
LEFT_POSITIVE = {
    "X": (1, 1, -1), "W": (240, 220, -13), "Y": (1, 0, 0), "Z": (0, 1, 0),
    "P": (10, -5, 1), "Q": (4, -4, -1), "R": (30, -10, 1), "S": (5, -10, -1),
    "A": (162, -2, -39), "B": (-243, -3, 163), "C": (31152, -264, -325),
    "D": (-22000, -220, 897), "E": (-1200, -20, 1), "F": (-140, -10, 9),
    "G": (980, -20, -49), "H": (-115, -1, 92),
}
ASTRA_WITNESS = {
    **ADD_ON_LINES, "P": (-160, -100, 81), "Q": (-5900, -1000, 2891),
    "R": (-200, -100, 78), "S": (8400, -1000, -3696),
}
BRIDGES = ("PR", "QS")
Y_ORDER = ("EY", "RY", "PY", "FY")
Z_ORDER = ("GZ", "SZ", "QZ", "HZ")


def ordered_coordinates(points, labels, index):
    values = [points[v][index] for v in labels]
    require(0 < values[0] and all(a < b for a, b in zip(values, values[1:])),
            "wrong physical order on a shared support")
    return [str(v) for v in values]


def check_literal_case(fixture, contacts, lines):
    labels, edges, adjacency, splits = fixture
    extra = [tuple(e) for e in contacts]
    augmented, new_splits = retain_and_extend(edges, adjacency, splits, labels, extra)
    require(augmented - edges == set(extra) and edges <= augmented, "lost an old contact")
    for v in labels:
        keep = set(adjacency[v])
        require(set(new_splits[v][i] & keep for i in range(2)) == set(splits[v]),
                f"the old blocks changed on {v}")
    cap = neighbors(augmented, labels)
    require(max(map(len, cap.values())) == 4 and {"Y", "W", "S"} <= set(cap["R"]),
            "contact cap or reserved R marks changed")
    points, record = geometry(labels, augmented, new_splits, lines, (58+len(extra), 32))
    y_order = ordered_coordinates(points, Y_ORDER, 1)
    z_order = ordered_coordinates(points, Z_ORDER, 0)
    px, qx = points["PX"], points["QX"]
    slopes = {v: Fraction(-lines[v][0], lines[v][1]) for v in "PQRS"}
    left_gate = 0 < px[0] < qx[0] and 0 < qx[1] < px[1]
    record.update({
        "added_contacts": contacts,
        "shared_support_orders": {"Y": dict(zip(Y_ORDER, y_order)),
                                  "Z": dict(zip(Z_ORDER, z_order))},
        "left_gate": left_gate,
        "right_positive": points["RW"][0] > 0 and points["SW"][1] > 0,
        "marked_contact_counts": {v: len(cap[v]) for v in labels},
        "slopes": {v: str(m) for v, m in slopes.items()},
    })
    return points, record, slopes


def single_bridge(fixture, contact, lines):
    points, result, slopes = check_literal_case(fixture, [contact], lines)
    require(result["left_gate"] and result["right_positive"] and
            all(m > 0 for m in slopes.values()), "lost the common positive chart")
    cross = verify_intersections(lines)
    poles = {v: (cross["Y"][v][1], cross["Z"][v][0]) for v in "XW"}
    left = parameters(points, poles["X"], "X", "P", "Q")
    right = parameters(points, poles["W"], "W", "R", "S")
    anchors = tuple(points[p][0] / poles[v][1] for p, v in
                    (("AX", "X"), ("BX", "X"), ("CW", "W"), ("DW", "W")))
    a0, a1, a2, a3 = anchors
    a_l, d_l, b_l, c_l, xi_l = left
    a_r, d_r, b_r, c_r, xi_r = right
    require(anchors == tuple(map(Fraction, ("1/4", "2/3", "1/5", "3/4")))
            and a0 < a_l < d_l < a1 and a_r < a2 < a3 < d_r
            and b_l < b_r and d_l < d_r and c_l < c_r and xi_l > a_l > a_r > xi_r,
            "lost the registered geometry of a single-contact control")
    return {**result, "normalized_charts": {
        "columns": ["a", "d", "b", "c", "Xi"],
        "left": list(map(str, left)), "right": list(map(str, right)),
        "markers": dict(zip(("AX", "BX", "CW", "DW"), map(str, anchors)))},
        "poles": {v: list(map(str, pole)) for v, pole in poles.items()}}


def add_missing_contact(fixture, lines):
    try:
        check_literal_case(fixture, BRIDGES, lines)
    except ValueError as rejected:
        require(str(rejected) in {f"nonseparated blocks on {v}" for v in "PQRS"},
                f"unexpected cause of rejection: {rejected}")
        return str(rejected)
    raise ValueError("accepted a fixed layout with both contacts in the obstructed region")


def both_bridges(fixture, lines, retain_left):
    points, result, slopes = check_literal_case(fixture, BRIDGES, lines)
    t = points["PQ"][0]
    w = points["RS"][0]
    require(slopes["S"] > 0 and min(t, 0) < w < max(t, 0) and points["PX"][0]*points["RW"][0] < 0,
            "lost the sign restriction from the independent consultation")
    require(result["left_gate"] == retain_left, "unexpected left gate")
    if not retain_left:
        return result
    m_p, m_q, m_r, m_s = (slopes[v] for v in "PQRS")
    p, r = points["PY"][1], points["RY"][1]
    q, s = points["QZ"][0], points["SZ"][0]
    require(0 < m_s < m_q < m_p < m_r, "the slope chain did not hold")
    ratios = (r+m_s*s)/(m_r-m_s), (p+m_q*q)/(m_p-m_q)
    require(ratios == (-w, -t) == (Fraction(2, 25), Fraction(9, 20))
            and points["RW"][0] == Fraction(-1, 100) and points["SW"][1] == Fraction(-1, 20),
            "the exact two-side escape changed")
    return {**result, "right_and_left_crossing_distances": list(map(str, ratios))}


def main():
    fixture = read_fixture()
    result = {
        "PR_only": single_bridge(fixture, "PR", ADD_ON_LINES),
        "QS_only": single_bridge(fixture, "QS", QS_ONLY),
        "both_bridges_with_positive_left": both_bridges(fixture, LEFT_POSITIVE, retain_left=True),
        "both_bridges_independent_witness": both_bridges(fixture, ASTRA_WITNESS, retain_left=False),
        "adding_the_other_contact_without_moving_lines": {
            "to_PR_only": add_missing_contact(fixture, ADD_ON_LINES),
            "to_QS_only": add_missing_contact(fixture, QS_ONLY),
        },
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
