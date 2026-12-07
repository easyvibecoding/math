"""Independent, exact controls reconstructed from the candidate PDF."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
import json


def edge(a, b):
    assert a != b
    return tuple(sorted((a, b)))


def circular_pairs(word):
    return list(zip(word, word[1:] + word[:1]))


def carrier(words):
    edges = [edge(a, b) for word in words for a, b in circular_pairs(word)]
    assert len(edges) == len(set(edges))
    assert set(Counter(v for pair in edges for v in pair).values()) == {4}
    blocks = Counter(v for word in words for v in word)
    assert set(blocks.values()) == {2}
    return sorted(edges)


def minimum_essential_cut(edges):
    vertices = sorted({v for pair in edges for v in pair})
    labels = {v: 1 << i for i, v in enumerate(vertices)}
    bit_pairs = [(labels[u], labels[v]) for u, v in edges]
    return min(
        sum(bool(mask & u) != bool(mask & v) for u, v in bit_pairs)
        for mask in range(1, 1 << len(vertices), 2)
        if 2 <= mask.bit_count() <= len(vertices) - 2
    )


def blue_runs(word, shared):
    return sum(u not in shared and v in shared for u, v in circular_pairs(word))


def smooth(words, name):
    before = carrier(words)
    shortcuts = []
    for word in words:
        for i, v in enumerate(word):
            if v == name:
                shortcuts.append(edge(word[i - 1], word[(i + 1) % len(word)]))
    assert len(shortcuts) == 2 and len(set(shortcuts)) == 2
    assert not set(shortcuts) & set(before)
    shortened = [[v for v in word if v != name] for word in words]
    assert set(carrier(shortened)) == {
        pair for pair in before if name not in pair
    } | set(shortcuts)
    return shortened, shortcuts


def lock_control():
    red = ["u0", "a0", "u1", "a1", "u2", "a2", "u0", "b0", "u1", "b1", "u2", "b2"]
    center = ["w0", "a2", "b0", "w0", "d0", "w1", "a0", "a1", "w1", "d1",
              "w2", "b1", "b2", "w2", "d2"]
    leaf = ["d0", "d1", "d2"]
    words = [red, center, leaf]
    shared = set(red) & set(center)
    after_w, shortcuts_w = smooth(words, "w0")
    after_a, shortcuts_a = smooth(after_w, "a2")
    runs = [blue_runs(case[1], set(case[0]) & set(case[1])) for case in (words, after_w, after_a)]
    assert runs == [3, 3, 3]
    # A single repeated W can locally support two locks. It closes a two-run cycle.
    overlap = ["d", "w", "a", "b", "w", "e"]
    assert blue_runs(overlap, {"a", "b", "d", "e"}) == 2
    return {"essential_cut": minimum_essential_cut(carrier(words)), "runs": runs,
            "shortcuts": [shortcuts_w, shortcuts_a], "shared_count": len(shared),
            "overlapping_locks_runs": 2}


def intersect(line1, line2):
    a, b, c = line1
    d, e, f = line2
    det = a * e - b * d
    assert det
    return (c * e - b * f) / det, (a * f - c * d) / det


def four_parallel_control():
    checked = Counter()
    max_left_distance = F(0)
    minimum_gap = None
    ungeneric_cases = 0
    for taps in ("ABC", "ABCD"):
        if len(taps) == 3:
            p = dict(zip(taps, map(F, (0, 0, 1))))
            partitions = {"U": ("TA", "BC"), "V": ("TB", "AC")}
            blue_options = [None]
            tied = ("A", "B")
        else:
            p = dict(zip(taps, map(F, (-1, 0, 0, 1))))
            partitions = {"U": ("AB", "CD"), "V": ("AC", "BD")}
            blue_options = [None] + [pair for pair in combinations(taps, 2) if pair != ("B", "C")]
            tied = ("B", "C")
        i, j = tied
        for ranks in permutations(range(1, len(taps) + 1)):
            q = {v: F(r, 100) for v, r in zip(taps, ranks)}
            lines = {v: (p[v] - q[v], F(2), p[v] + q[v]) for v in taps}
            sign_u = 1 if q[i] < q[j] else -1
            lines.update({v: (F(1), F(-s, 100), -1 + F(s, 50))
                          for v, s in (("U", sign_u), ("V", -sign_u))})
            for blue in blue_options:
                marks = {v + t: intersect(lines[v], lines[t]) for v in partitions for t in taps}
                if len(taps) == 3:
                    marks["T"] = intersect(lines["U"], lines["V"])
                    assert marks["T"] == (F(-1), F(-2))
                for v, (lower, upper) in partitions.items():
                    ys = lambda block: [marks[t if t == "T" else v + t][1] for t in block]
                    gap = min(ys(upper)) - max(ys(lower))
                    assert gap > 0
                    minimum_gap = gap if minimum_gap is None else min(minimum_gap, gap)
                for name, (x, y) in marks.items():
                    assert x < 0
                    max_left_distance = max(max_left_distance, abs(x + 1))
                if blue:
                    marks["".join(blue)] = intersect(*(lines[v] for v in blue))
                    assert marks["".join(blue)][0] > 0
                ungeneric_cases += any(
                    a * x + b * y == c
                    for name, (x, y) in marks.items()
                    for v, (a, b, c) in lines.items()
                    if v not in ("UV" if name == "T" else name)
                )
                checked[len(taps)] += 1
    assert max_left_distance < F(31, 1000)
    return {"cases": dict(checked), "minimum_strict_gap": str(minimum_gap),
            "max_distance_to_left_frame": str(max_left_distance),
            "preperturbation_triple_cases": ungeneric_cases}


def low_cut_control():
    red = ["U", "V", "B", "U", "C", "V", "A"]
    blue = ["A", "B", "C", "D0", "D1", "D2", "D3", "D4"]
    third = ["D0", "D2", "D4", "D1", "D3"]
    edges = carrier([red, blue, third])
    old = {"A", "B", "C", "U", "V"}
    old_cut = sum((u in old) != (v in old) for u, v in edges)
    assert old_cut == 2
    survivors = []
    for low, high in product(permutations(("T", "UA")), permutations(("UB", "UC"))):
        order = low + high
        if any(order.index("T") < order.index(v) < order.index("UB") for v in ("UA", "UC")):
            continue
        survivors.append(order)
    assert survivors == [("UA", "T", "UB", "UC")]
    side_witnesses = [
        [ua, uc, va, vc] for ua, uc, va, vc in product((-1, 1), repeat=4)
        if ua != uc and ua == va and uc == vc and va == vc
    ]
    assert not side_witnesses
    return {"completed_vertices": 10, "occurrence_cycle_lengths": [7, 8, 5],
            "old_cut": old_cut, "necessary_u_order": survivors[0],
            "possible_side_assignments": len(side_witnesses)}


def rank(matrix):
    rows = [list(map(F, row)) for row in matrix]
    r = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        for i in range(r + 1, len(rows)):
            if rows[i][j]:
                factor = rows[i][j] / rows[r][j]
                for k in range(j, len(rows[i])):
                    rows[i][k] -= factor * rows[r][k]
        r += 1
        if r == len(rows):
            break
    return r


def stress_control():
    groups = [
        ("u0", "v0", ["a01", "b01", "a02", "b02"]),
        ("u1", "v1", ["a01", "b01", "a12", "b12"]),
        ("u2", "v2", ["a02", "b02", "a12", "b12"]),
    ]
    words = [[u, a, v, c, u, d, v, b] for u, v, (a, b, c, d) in groups]
    edges = carrier(words)
    vertices = sorted({v for pair in edges for v in pair})
    columns = {v: 2 * i for i, v in enumerate(vertices)}
    rows = []
    stresses = []
    row_edges = []
    for color, (u, v, (a, b, c, d)) in enumerate(groups):
        labels = {a: (-1, 3), b: (0, 0), c: (2, 2), d: (1, 1)}
        coeffs = {a: 0, b: 1, c: 1, d: -2}
        stress = [0] * (2 * len(vertices))
        for tap, (first, second) in labels.items():
            for start, finish, value in ((u, tap, first), (tap, v, second)):
                lam = value + 10 * color
                row = [0] * (2 * len(vertices))
                row[columns[start]:columns[start] + 2] = [1, lam]
                row[columns[finish]:columns[finish] + 2] = [-1, -lam]
                stresses.append((color, coeffs[tap]))
                rows.append(row)
                row_edges.append(edge(start, finish))
                stress = [x + coeffs[tap] * y for x, y in zip(stress, row)]
        assert not any(stress)
    assert sorted(row_edges) == edges
    full_rank = rank(rows)
    deletion_ranks = {v: rank([row for row, pair in zip(rows, row_edges) if v not in pair])
                      for v in vertices}
    stress_rank = rank([[coefficient if color == i else 0 for color, coefficient in stresses]
                        for i in range(3)])
    assert stress_rank == 3 and full_rank <= 2 * len(vertices) - 3
    assert max(deletion_ranks.values()) <= 2 * len(vertices) - 5
    return {"n": len(vertices), "m": len(edges), "essential_cut": minimum_essential_cut(edges),
            "stress_rank": stress_rank, "direction_rank": full_rank, "deletion_ranks": deletion_ranks}


if __name__ == "__main__":
    print(json.dumps({"locks": lock_control(), "terminal": four_parallel_control(),
                      "low_cut": low_cut_control(), "stresses": stress_control()}, indent=2))
