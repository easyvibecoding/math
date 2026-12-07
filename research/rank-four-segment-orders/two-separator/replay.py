"""Reproduce exact controls. JSON is portable, with no timing claims."""

import json
from fractions import Fraction as F
from itertools import combinations, product

from cycle_square import cycle_controls
from probe import det, intersection, sign, triangle, triangle_probe
from separator import STATES, from_lines, labels, orders, solve_bag, solve_tree, split_block


def subt(p, q):
    return tuple(a - b for a, b in zip(p, q))


def transfer(layout, target, poles):
    p = intersection(*(layout[u] for u in poles))
    new_p = intersection(*(target[u] for u in poles))
    b, c = (subt(layout[u][0], p) for u in poles)
    new_b, new_c = (subt(target[u][0], new_p) for u in poles)

    def linear(v):
        r, s = det(v, c) / det(b, c), det(b, v) / det(b, c)
        return tuple(r * x + s * y for x, y in zip(new_b, new_c))

    def point(q):
        return tuple(x + y for x, y in zip(new_p, linear(subt(q, p))))

    return {u: (point(q), linear(d)) for u, (q, d) in layout.items()}


def sign_at(line, p):
    q, d = line
    k = 0 if d[0] else 1
    return sign((p[k] - q[k]) / d[k])


def pair_states(layout):
    return {(u, v): tuple(sign_at(layout[i], intersection(layout[u], layout[v]))
                          for i in (u, v)) for u, v in combinations(sorted(layout), 2)}


def layout(slopes, shift):
    return {i: ((F(0), F(k * k + shift)), (F(1), F(k)))
            for i, k in enumerate(slopes)}


def assert_generic(lines):
    assert all(det(a[1], b[1]) for a, b in combinations(lines.values(), 2))
    for a, b, c in combinations(lines.values(), 3):
        assert det(subt(intersection(a, b), c[0]), c[1])


def alignment_control():
    left = layout((0, 1, 3), 0)
    right = layout((0, 2, 5), 3)
    # A third line is numbered 3 on the right, disjoint from left internals.
    right[3] = right.pop(2)
    assert pair_states(left)[0, 1] == pair_states(right)[0, 1] == (-1, -1)
    right_moved = transfer(right, left, (0, 1))
    for u in (0, 1):
        assert right_moved[u][0] == left[u][0]
        assert det(right_moved[u][1], left[u][1]) == 0
        assert right_moved[u][1][0] > 0
    assert pair_states(right_moved) == pair_states(right)
    full = {**right_moved, **left}
    assert_generic(full)
    assert all(pair_states(full)[e] == s for e, s in pair_states(left).items())
    assert all(pair_states(full)[e] == s for e, s in pair_states(right).items())
    return len(full), list(pair_states(full)[0, 1])


def balanced_side_controls():
    # Only these fixed graph shapes, not an enumeration of all proper cuts.
    n4 = (4, ((0, 2), (0, 3), (1, 2), (1, 3), (2, 3)))
    n5 = (5, ((0, 2), (0, 3), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4)))
    summary = {}
    for n, graph in (n4, n5):
        neighbours = [tuple(v if u == i else u for u, v in graph if i in (u, v))
                      for i in range(n)]
        choices = []
        for i, row in enumerate(neighbours):
            if i < 2:  # The labels at the probes matter.
                plus = tuple(a for k in range(3) for a in combinations(row, k))
            elif len(row) == 3:  # Fix one orientation of each internal split.
                plus = tuple(combinations(row, 1))
            else:
                plus = tuple(a for a in combinations(row, 2) if row[0] in a)
            choices.append(tuple((tuple(j for j in row if j not in a), a) for a in plus))
        patterns = list(product(*choices))
        for pattern in patterns:
            rules = labels(dict(enumerate(pattern)))
            for state in STATES:
                rules[0, 1] = frozenset({state})
                assert solve_bag(range(n), rules), (n, pattern, state)
        summary[str(n)] = {"pole_labels_and_internal_splits": len(patterns), "states_each": 4}
    return summary


def four_state_control():
    cycle = {i: (((i - 1) % 5, (i + 1) % 5), ((i - 2) % 5, (i + 2) % 5))
             for i in range(5)}
    rules = labels(cycle)
    pair = (0, 1)
    bag = set(range(5))
    expected = STATES - {(-1, -1)}
    unmarked = {e: allowed for e, allowed in rules.items() if e != pair}
    # Exact catalogue both accepts the three states and rejects the fourth.
    assert {state for state in STATES
            if solve_bag(bag, {**unmarked, pair: frozenset({state})})} == expected
    # Place the real pair (0,1) on the edge-only side.
    feasible, tables = solve_tree([set(pair), bag], [(0, 1)], rules)
    assert not feasible and tables[1] == expected
    assert solve_bag(set(pair), {pair: rules[pair]})
    for state in expected:
        feasible, _ = solve_tree([set(pair), bag], [(0, 1)],
                                 {**unmarked, pair: frozenset({state})})
        assert feasible
    return {"unmarked_piece_table": sorted(expected),
            "edge_only_piece_table": sorted(rules[pair]),
            "union_feasible": False, "proper_two_cut": False}


def chain_control(cells=9):
    adjacency = {(i, j) for k in range(cells)
                 for i in (2 * k, 2 * k + 1) for j in (2 * k + 2, 2 * k + 3)}
    n = 2 * (cells + 1)
    bags, tree = split_block(range(n), adjacency)
    constraints = from_lines(adjacency)
    for root in (0, len(bags) - 1):
        feasible, tables = solve_tree(bags, tree, constraints, root)
        assert feasible and len(tables) == len(bags) - 1
    # Compare with a direct exact oracle on several small multi-bag instances.
    diamond = ((0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    small = {*diamond, (0, 4), (1, 4)}
    b, tree = split_block(range(5), small)
    base = from_lines(small)
    assert len(b) > 1 and max(map(len, b)) == 4
    for state in (None, *sorted(STATES)):
        instance = dict(base)
        if state is not None:
            instance[0, 1] = frozenset({state})
        agrees, _ = solve_tree(b, tree, instance)
        assert agrees == solve_bag(range(5), instance)
    for bad in (([{0, 1}, {1, 2}, {0, 2}], [(0, 1), (1, 2)], {}),
                ([{0, 1}, {1, 2}], [(0, 1)], {(0, 2): STATES}),
                ([{0, 1, 2}, {0, 1, 2, 3}], [(0, 1)], {})):
        try:
            solve_tree(*bad)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted an invalid decomposition")
    return {"lines": n, "contacts": len(adjacency), "block_cycle_rank": len(adjacency) - n + 1,
            "bags": len(bags), "largest_bag": max(map(len, bags)),
            "small_direct_crosschecks": 5, "invalid_decompositions_rejected": 3}


def cycle_clause_controls():
    # Use far-negative/near-positive orientation as in cycle_square.py.
    n = 5
    full = labels({i: (((i - 2) % n, (i + 2) % n), ((i - 1) % n, (i + 1) % n))
                   for i in range(n)})
    result = {}
    for distance in (1, 2):
        pair = (0, distance)
        allowed = {state for state in STATES
                   if solve_bag(range(n), {**full, pair: frozenset({state})})}
        assert allowed == STATES - full[pair]
        result[str(distance)] = sorted(allowed)
    return result


def three_cut_control():
    # Five-line, nine-contact obstruction in the companion note, based at 0.
    blocks = {
        0: ((2,), (3, 4)), 1: ((2,), (3, 4)), 2: ((0, 1), (3, 4)),
        3: ((0, 1), (2, 4)), 4: ((0, 2), (1, 3)),
    }
    rules = labels(blocks)
    boundary = {2, 3, 4}
    shared = {e: sorted(s) for e, s in rules.items() if set(e) <= boundary}
    for extra in (0, 1):
        piece = boundary | {extra}
        assert solve_bag(piece, {e: s for e, s in rules.items() if set(e) <= piece})
    assert not solve_bag(range(5), rules)
    return {"both_pieces_feasible": True,
            "shared_pair_states": [[list(e), s] for e, s in sorted(shared.items())],
            "union_feasible": False}


def metric_controls():
    v, s = F(1, 2), F(1)
    results, state = [], None
    for u in map(F, ("1/4", "1/3", "2/5")):
        states = pair_states(dict(enumerate(triangle(u, v, s))))
        if state is None:
            state = states
        assert states == state
        w = triangle_probe(u, v, s)
        assert (w is not None) == (u * (1 - v) > s * (v - u))
        results.append({"u": str(u), "feasible": w is not None,
                        "inserted_line": [str(x) for x in w] if w else None})
    accepted = 0
    grid = tuple(F(k, 8) for k in range(1, 8))
    sizes = tuple(F(k, 3) for k in (1, 3, 6, 10))
    for u, v, s in product(grid, grid, sizes):
        got = triangle_probe(u, v, s) is not None
        assert got == (u * (1 - v) > s * (v - u)), (u, v, s)
        accepted += got
    return {"fixed_triangle_cases": results, "exact_lp_crosschecks": len(grid)**2 * len(sizes),
            "accepted_in_grid": accepted}


if __name__ == "__main__":
    print(json.dumps({"labelled_orders": {i: len(orders(i)) for i in range(2, 6)},
                      "alignment_example": alignment_control(),
                      "balanced_poles": balanced_side_controls(),
                      "edge_only_incompatible_state": four_state_control(),
                      "bounded_core_chain": chain_control(),
                      "three_cut_control": three_cut_control(),
                      "three_contact_probe": metric_controls(),
                      "cycle_squares": cycle_controls(),
                      "cycle_clause_at_five_lines": cycle_clause_controls()}, indent=2))
