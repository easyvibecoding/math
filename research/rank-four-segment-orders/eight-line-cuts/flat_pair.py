"""Exact near-line insertion of two adjacent three-contact supports."""

import json
import sys
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "three-contact-cuts"))
from glue import affine_transport, at, contact, generic, inside

CANONICAL = {"X": ((0, 0), (1, 0)), "Y": ((0, 0), (0, 1)),
             "Z": ((0, 1), (1, -1))}
FREE = None, None


def sign(x):
    return (x > 0) - (x < 0)


def gate(value, interval):
    """Allowed direction off a limiting value, or None outside the closure."""
    if inside(value, interval):
        return 0
    lower, upper = interval
    if value == lower:
        return 1
    if value == upper:
        return -1
    return None


def extreme(coords, singleton):
    """Order of the three marks named common, remote, mutual."""
    if singleton is None:
        return True
    t = coords[singleton]
    return all(t < v for i, v in enumerate(coords) if i != singleton) or all(
        t > v for i, v in enumerate(coords) if i != singleton)


def cell_samples(breaks):
    """At most three independently chosen ordered values in each open cell."""
    keys = sorted(set(breaks))
    result = [keys[0]-k for k in (3, 2, 1)]
    for low, high in zip(keys, keys[1:]):
        result += [low+F(k, 4)*(high-low) for k in (1, 2, 3)]
    result += [keys[-1]+k for k in (1, 2, 3)]
    return result


def choose_chamber(xp, xq, y_window, z_window, singletons, forbidden):
    for lower, upper in (xp, xq, y_window, z_window):
        if lower is not None and upper is not None and lower >= upper:
            raise ValueError("contact windows must be nonempty and open")
    y_direction, z_direction = gate(0, y_window), gate(1, z_window)
    if y_direction is None or z_direction is None:
        return None
    breaks = {F(0), F(1), *forbidden}
    breaks.update(F(t) for window in (xp, xq) for t in window if t is not None)
    samples = cell_samples(breaks)
    for a, d, r in product((s for s in samples if inside(s, xp)),
                           (s for s in samples if inside(s, xq)), samples):
        if len({a, d, r}) != 3:
            continue
        if not extreme((a, 0, r), singletons[0]) or not extreme((d, 1, r), singletons[1]):
            continue
        left_change = sign(-a/(r-a))
        right_change = sign((d-1)/(r-d))
        for direction in (1, -1):
            if ((not y_direction or direction*left_change == y_direction)
                    and (not z_direction or direction*right_change == z_direction)):
                return a, d, r, direction
    return None


def insert_pair(layout, xp, xq, y_window, z_window, singleton_p, singleton_q):
    """Layout uses the normalized XY, XZ and YZ triangle of supports."""
    if "P" in layout or "Q" in layout or not generic(layout.values()):
        raise ValueError("require a generic arrangement and fresh labels P,Q")
    frame = [at(layout[a], contact(layout[a], layout[b])[0])
             for a, b in ("XY", "XZ", "YZ")]
    if frame != [(0, 0), (1, 0), (0, 1)]:
        raise ValueError("require normalized boundary triangle")
    old_on_x = [at(layout["X"], contact(layout["X"], line)[0])[0]
                for i, line in layout.items() if i != "X"]
    choice = choose_chamber(xp, xq, y_window, z_window,
                            (singleton_p, singleton_q), old_on_x)
    if choice is None:
        return None
    a, d, r, direction = choice
    t = F(direction, 16)
    while True:
        p = (a, 0), (1, t/(r-a))
        q = (d, 0), (1, t/(r-d))
        later = {**layout, "P": p, "Q": q}
        if generic(later.values()):
            w = at(p, contact(p, layout["Y"])[0])
            z = at(q, contact(q, layout["Z"])[0])
            if (inside(w[1], y_window) and inside(z[0], z_window)
                    and extreme((a, w[0], r), singleton_p)
                    and extreme((d, z[0], r), singleton_q)):
                assert at(p, contact(p,q)[0]) == (r,t)
                return later, (a, d, r, t, w[1], z[0])
        t /= 2


def normalized(layout):
    vertices = [at(layout[i], contact(layout[i], layout[j])[0])
                for i, j in ("XY", "XZ", "YZ")]
    transport = affine_transport(vertices, ((0, 0), (1, 0), (0, 1)))
    return {i: transport(line) for i, line in layout.items()}


def patched_prism(size):
    """Replace a prism edge by X and attach an adjacent pair P,Q."""
    vertices = {(level, i): f"N{level}-{i}" for level in range(2) for i in range(size)}
    vertices.update({(0, 0): "Y", (0, 1): "D", (1, 0): "Z"})
    old_edges = {frozenset((vertices[level, i], vertices[level, (i+1) % size]))
                 for level in range(2) for i in range(size)}
    old_edges |= {frozenset((vertices[0, i], vertices[1, i])) for i in range(size)}
    old_edges.remove(frozenset("YD"))
    old_edges |= {frozenset(e) for e in ("YX","XD")}
    edges = old_edges | {frozenset(e) for e in ("XP","XQ","YP","ZQ","PQ")}
    supports = sorted(vertices.values()) + ["X"]
    full = supports + ["P", "Q"]

    def connected(kept):
        closure = {min(kept)}
        while True:
            reached = closure | {v for e in edges if e <= kept and e & closure for v in e}
            if reached == closure:
                return reached == kept
            closure = reached

    assert all(connected(set(full) - set(pair)) for pair in combinations(full, 2))
    assert max(sum(v in e for e in edges) for v in full) == 4
    fixed = normalized({v: ((0, k*k), (1, k)) for k,v in enumerate(supports)})
    y_contacts = [at(fixed["Y"], contact(fixed["Y"], fixed[v])[0])[1]
                  for e in old_edges if "Y" in e for v in e - {"Y", "X"}]
    if all(y > 0 for y in y_contacts):
        y_window = None, min(y_contacts)
    else:
        assert all(y < 0 for y in y_contacts)
        y_window = max(y_contacts), None
    divider = at(fixed["X"], contact(fixed["X"], fixed["D"])[0])[0] / 2
    layout, values = insert_pair(fixed, (None, divider), (divider, None), y_window, FREE, 1, 1)
    i, j, _, _, contact_y, _ = values
    assert i < divider < j and inside(contact_y, y_window)
    return {"supports": len(full), "contacts": len(edges), "three_connected": True,
            "generic_rational_layout": generic(layout.values())}


def controls():
    trials = 0
    for u, s, t, p, q in product(map(F, (-2, 0, F(1, 2), 1, 2)), (-1, 1), (-1, 1),
                                 range(3), range(3)):
        interval = lambda side: (u, None) if side == 1 else (None, u)
        got = insert_pair(CANONICAL, interval(s), interval(t), FREE, FREE, p, q)
        assert got is not None
        trials += 1
    edge_case = insert_pair(CANONICAL, (None, F(1, 2)), (F(1, 2), None),
                            (0, None), (None, 1), None, None)
    assert edge_case is not None
    assert insert_pair(CANONICAL, (None, 0), (1, None),
                       FREE, FREE, 1, 1) is None
    assert insert_pair(CANONICAL, FREE, FREE, FREE, (None, F(1, 2)),
                       None, None) is None
    return {"halfline_and_singleton_controls": trials,
            "one_sided_boundary_example": list(map(str, edge_case[1])),
            "different_poles_tight_window_chamber_impossible": True,
            "outside_closure_chamber_impossible": True,
            "unbounded_prism_patch_controls": [patched_prism(m) for m in (3,6,12)]}


if __name__ == "__main__":
    print(json.dumps(controls(), indent=2))
