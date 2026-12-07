"""Check the complete marker-matching obstruction test over the rationals."""

import json
import sys
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

from replay import geometry, neighbors, read_fixture, require, retain_and_extend


MARKERS = "ABCDEFGH"
CYCLE = "PQSR"
CENTERS = "XYZW"
CORE = CENTERS + CYCLE
BRIDGES = ("PR", "QS")
TARGET = ("AC", "BD", "EG", "FH")
AXES = (("EY", "RY", "PY", "FY"), ("GZ", "SZ", "QZ", "HZ"))
MINOR = ("ABCD", "AH", "AXP", "YED", "YFGH", "YP", "RWD", "RSZH", "RP")
GUARD_VARIANTS = {
    "lower_Y_negative": "r_positive",
    "lower_Z_negative": "s_positive",
    "left_x_order_reversed": "left_x_order",
    "left_y_order_reversed": "left_y_order",
    "left_QX_height_negative": "left_QX_positive",
    "four_outer_orders_reversed": None,
}


def point_table(record):
    return {key: tuple(map(Fraction, row)) for key, row in record["points"].items()}


def matchings(available, permitted):
    if not available:
        yield ()
        return
    u = available[0]
    yield from matchings(available[1:], permitted)
    for i, v in enumerate(available[1:], 1):
        if u+v in permitted:
            for tail in matchings(available[1:i] + available[i+1:], permitted):
                yield (u+v, *tail)


def complete_catalog(allowed):
    all_matchings = tuple(matchings(MARKERS, allowed))
    maximal = set()
    for matching in all_matchings:
        free = set(MARKERS) - set("".join(matching))
        if all(not set(edge) <= free for edge in allowed):
            maximal.add(matching)
    require(len(all_matchings) == len(set(all_matchings)), "a partial matching is duplicated")
    require(all(any(set(matching) <= set(m) for m in maximal) for matching in all_matchings),
            "a partial matching has no maximal extension")
    require(sum(len(m) == 4 for m in maximal) == 31 and
            sum(len(m) == 3 for m in maximal) == 40 and len(maximal) == 71,
            "unexpected maximal matching counts")
    return all_matchings, maximal


def blocks_on_core(full_splits):
    labels = set(CORE)
    return {v: {part & labels for part in full_splits[v]} for v in CORE}


def is_symmetry(mapping, blocks):
    return all({frozenset(mapping[w] for w in part) for part in blocks[v]} ==
               set(blocks[mapping[v]]) for v in mapping)


def symmetries(old_edges, splits):
    """The private four-cycle determines the core's binary split symmetries."""
    core_adjacency = neighbors({e for e in old_edges if set(e) <= set(CORE)}, CORE)
    center_for = {frozenset(core_adjacency[v]): v for v in CENTERS}
    core_symmetries = []
    for cycle in (CYCLE, CYCLE[::-1]):
        for i in range(4):
            targets = cycle[i:]+cycle[:i]
            mapping = dict(zip(CYCLE, targets))
            mapping.update({
                c: center_for[frozenset(mapping[w] for w in core_adjacency[c])] for c in CENTERS
            })
            if is_symmetry(mapping, blocks_on_core(splits)):
                core_symmetries.append(mapping)
    reflection = dict(zip("XYZWPQRS", "XZYWQPSR"))
    identity = dict(zip(CORE, CORE))
    require(len(core_symmetries) == 2 and reflection in core_symmetries
            and identity in core_symmetries, "wrong core symmetries")
    wings = dict(zip(CENTERS, ("AB", "EF", "GH", "CD")))
    extensions = []
    for core_mapping in core_symmetries:
        for flips in product((False, True), repeat=4):
            mapping = dict(core_mapping)
            for center, flip in zip(CENTERS, flips):
                target = wings[core_mapping[center]]
                mapping.update(zip(wings[center], target[::-1] if flip else target))
            if is_symmetry(mapping, splits):
                extensions.append(mapping)
    require(extensions == [dict(zip(CORE+MARKERS, CORE+MARKERS))],
            "the full old carrier has a nonidentity symmetry")
    return {"core": core_symmetries, "full_old": extensions}


def check_nonplanar(edges):
    paths = tuple(MINOR)
    require({(path[0], path[-1]) for path in paths} ==
            {(u, v) for u in "AYR" for v in "DHP"}, "the minor is missing a branch pair")
    used_internals = [v for path in paths for v in path[1:-1]]
    require(len(used_internals) == len(set(used_internals)) and
            set(used_internals).isdisjoint("AYRDHP"), "intersecting subdivision paths")
    require(all(tuple(sorted((u, v))) in edges for path in paths
                for u, v in zip(path, path[1:])), "the subdivision uses an unmarked edge")
    return {"branch_parts": ["AYR", "DHP"], "subdivision_paths": paths, "split_planar": False}


def guards(points):
    p, r = points["PY"][1], points["RY"][1]
    q, s = points["QZ"][0], points["SZ"][0]
    px, qx = points["PX"], points["QX"]
    require(r < p and s < q, "unexpected ordering of the two block pairs")
    return {"r_positive": r > 0, "s_positive": s > 0,
            "left_PX_positive": px[0] > 0, "left_x_order": px[0] < qx[0],
            "left_QX_positive": qx[1] > 0, "left_y_order": qx[1] < px[1]}


def outer_orders(points):
    return {u+"<"+v: points[u][coord] < points[v][coord]
            for coord, (a, b, c, d) in ((1, AXES[0]), (0, AXES[1]))
            for u, v in ((a, b), (c, d))}


def lift(fixture, lines, chords):
    labels, baseline_edges, adjacency, original_splits = fixture
    added = tuple(map(tuple, BRIDGES+chords))
    edges, splits = retain_and_extend(baseline_edges, adjacency, original_splits, labels, added)
    size = 60+len(chords), 32
    require(edges - baseline_edges == set(added) and baseline_edges <= edges,
            "a marked contact is missing or unexpected")
    for v in labels:
        require({part & set(adjacency[v]) for part in splits[v]} == set(original_splits[v]),
                f"the old blocks changed on {v}")
    counts = {v: len(ns) for v, ns in neighbors(edges, labels).items()}
    require(all(counts[v] == 4 for v in CORE) and max(counts.values()) == 4,
            "the original saturated core or the contact cap changed")
    points, literal = geometry(labels, edges, splits, lines, size)
    return points, {"literal": literal, "point_segment_count": size,
                    "marked_contact_counts": counts}


def controls(fixture, previous):
    raw = json.loads((HERE / "guard-certificates.json").read_text())
    require(set(raw) == set(GUARD_VARIANTS) | {"right_baseline_below"},
            "an independence control is missing")
    result = {}
    for name, omitted in GUARD_VARIANTS.items():
        points, witness = lift(fixture, raw[name], ())
        guard = guards(points)
        order = outer_orders(points)
        require({k for k, v in guard.items() if not v} == ({omitted} if omitted else set()),
                f"unintended failure of a guard in {name}")
        require(all(value == bool(omitted) for value in order.values()),
                f"unintended full marked orders in {name}")
        result[name] = {"point_segment_count": witness["point_segment_count"],
                        "guards": guard, "outer_orders": order,
                        "coordinates": {p: witness["literal"]["points"][p] for p in
                                        (*AXES[0], *AXES[1], "PX", "QX", "RW", "SW")}}
    a, b, _ = raw["left_QX_height_negative"]["S"]
    require(Fraction(-a, b) == Fraction(-1, 2), "the negative-slope S control changed")
    below, _ = lift(fixture, raw["right_baseline_below"], ())
    a, b, _ = raw["right_baseline_below"]["S"]
    n = Fraction(-a, b)
    at_zero = below["RY"][1]+n*below["SZ"][0]
    require(n > 0 and at_zero == Fraction(-1, 10) and all(outer_orders(below).values()),
            "the negative comparison at Y changed")
    result["right_baseline_below"] = {"S_slope": str(n), "R_at_0_minus_S_at_0": str(at_zero),
                                      "outer_orders": outer_orders(below)}
    independent = point_table(previous["both_bridges_independent_witness"])
    earlier = guards(independent)
    require(not earlier["left_PX_positive"] and all(outer_orders(independent).values())
            and independent["QX"][0] < independent["QZ"][0],
            "the earlier countermodel for x(PX) changed")
    result["earlier_negative_PX"] = {"source": "../results.json",
        "record": "both_bridges_independent_witness", "guards": earlier,
        "x_PX": str(independent["PX"][0]), "x_QX": str(independent["QX"][0]),
        "x_QZ": str(independent["QZ"][0])}
    return result


def verify_catalog(fixture, previous, maximal):
    raw = json.loads((HERE / "marker-certificates.json").read_text())
    require(set(raw) == {"".join(m) for m in maximal}, "the certificates omit a maximal matching")
    core = {v: previous["both_bridges_with_positive_left"]["supports"][v] for v in CORE}
    summary = {}
    example = None
    for matching in sorted(maximal):
        key = "".join(matching)
        require(set(raw[key]) == set(MARKERS), "wrong support labels in marker certificate")
        points, witness = lift(fixture, {**core, **raw[key]}, matching)
        require(all(guards(points).values()) and all(outer_orders(points).values()),
                "a marker certificate left the prescribed order region")
        require(points["RW"][0] == Fraction(-1, 100) and points["SW"][1] == Fraction(-1, 20),
                "a marker certificate lost a necessary right-side change")
        summary[key] = witness["point_segment_count"]
        if matching == TARGET:
            example = {"added_contacts": BRIDGES+matching, **witness,
                       "guards": guards(points), "outer_orders": outer_orders(points)}
    require(example is not None, "the four-chord blocker test is missing")
    return summary, example


def main():
    fixture = read_fixture()
    labels, edges, adjacency, splits = fixture
    old, augmented_splits = retain_and_extend(edges, adjacency, splits, labels,
                                              tuple(map(tuple, BRIDGES)))
    permitted = {"".join(e) for e in combinations(MARKERS, 2)} - {"".join(e) for e in old}
    all_matchings, maximal = complete_catalog(permitted)
    earlier = json.loads((HERE.parent / "results.json").read_text())
    catalog, example = verify_catalog(fixture, earlier, maximal)
    print(json.dumps({"matchings": {"all": len(all_matchings), "maximal": catalog},
                      "four_chord_test": example,
                      "guard_controls": controls(fixture, earlier),
                      "planarity": check_nonplanar(old),
                      "automorphisms": symmetries(old, augmented_splits)}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
