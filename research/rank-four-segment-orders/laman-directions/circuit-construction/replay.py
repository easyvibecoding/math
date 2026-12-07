"""Replay the rational layouts of subquartic circuits and the cut-based test."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, count, product
import json
from pathlib import Path
from random import Random
import runpy


HERE = Path(__file__).resolve().parent
CORE = runpy.run_path(str(HERE.parent / "replay.py"))
FIVE = runpy.run_path(str(HERE.parents[1] / "five_lines.py"))
GEO = CORE["GEOMETRY"]
contact = CORE["contact"]
meet = GEO["meeting"]
through = GEO["through"]
orders_valid = GEO["orders_valid"]
generic = GEO["generic"]
axis = GEO["SIDE"].axis


def adjacency(vertices, edges):
    graph = {v: set() for v in vertices}
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
    return graph


def augmented(vertices, edges):
    graph = adjacency(vertices, edges)
    root = min(vertices)-1
    capacity = {v: dict.fromkeys(g, 1) for v, g in graph.items()}
    capacity[root] = {}
    for v, g in graph.items():
        assert len(g) <= 4
        if len(g) < 4:
            capacity[root][v] = capacity[v][root] = 4-len(g)
    return root, capacity


def small_cut(capacity, starts, ends, limit):
    """Return a source shore of capacity < limit, or prove limit units flow."""
    residual = {v: links.copy() for v, links in capacity.items()}
    for _ in range(limit):
        parent = dict.fromkeys(starts)
        queue = deque(starts)
        target = None
        while queue and target is None:
            u = queue.popleft()
            for v, cap in residual[u].items():
                if cap and v not in parent:
                    parent[v] = u
                    if v in ends:
                        target = v
                        break
                    queue.append(v)
        if target is None:
            return set(parent)
        while parent[target] is not None:
            u = parent[target]
            residual[u][target] -= 1
            residual[target][u] += 1
            target = u
    return None


def density_witness(vertices, edges):
    if vertices:
        root, capacity = augmented(vertices, edges)
        for v in vertices:
            shore = small_cut(capacity, (v,), {root}, 4)
            if shore is not None:
                return sorted(shore)
    return None


def is_circuit(vertices, edges):
    if len(vertices) < 4 or len(edges) != 2*len(vertices)-2:
        return False
    root, capacity = augmented(vertices, edges)
    # A violation on a proper set of size >= 2 contains an edge.
    return all(small_cut(capacity, (u, v), {root, w}, 6) is None
               for u, v in edges for w in vertices if w not in (u, v))


def pair_cut(vertices, edges):
    graph = adjacency(vertices, edges)
    for x, y in combinations(vertices, 2):
        rest = set(vertices)-{x, y}
        start = min(rest)
        seen, queue = {start}, deque([start])
        while queue:
            u = queue.popleft()
            for v in sorted((graph[u] & rest)-seen):
                seen.add(v)
                queue.append(v)
        if seen != rest:
            return (x, y), (seen | {x, y}, (rest-seen) | {x, y})
    return None


def remove_contact(blocks, old, replacement=None):
    rows = tuple(tuple(w if w != old else replacement for w in block
                       if w != old or replacement is not None) for block in blocks)
    return tuple(block for block in rows if block) or ((),)


def point_at(line, ax, t):
    a, b, c = line
    if ax == 0:
        return t, -(a*t+c)/b
    return -(b*t+c)/a, t


def add_on_old_line(profile, reduced, lines, c, v):
    line = lines[c]
    ax = axis(line)
    blocks = profile[c]
    value = {u: meet(lines, c, u)[ax] for block in reduced[c] for u in block}
    forbidden = {meet(lines, c, u)[ax] for u in lines if u != c}
    if len(blocks) == 1:
        return point_at(line, ax, max(forbidden, default=Q(0))+1)
    our, other = sorted(blocks, key=lambda group: v not in group)
    our = [value[u] for u in our if u != v]
    other = sorted(value[u] for u in other)
    if not our:
        return point_at(line, ax, min(forbidden)-1)
    old, = our
    if old < other[0]:
        a, b = old, other[0]
    else:
        assert old > other[-1]
        a, b = other[-1], old
    for k in count(2):
        trial = a+(b-a)/k
        if trial not in forbidden:
            return point_at(line, ax, trial)


def insert(profile, reduced, lines, v, a, b, c):
    p = meet(lines, a, b)
    q = add_on_old_line(profile, reduced, lines, c, v)
    dx, dy = q[0]-p[0], q[1]-p[1]
    for k in count(1):
        for t in (Q(1, 2**k), -Q(1, 2**k)):
            r = p[0]-t*dy, p[1]+t*dx
            trial = lines | {v: through(q, r)}
            if generic(trial) and orders_valid(profile, trial):
                assert meet(trial, v, c) == q
                return trial, k


def augmented_profile(profile, poles, side):
    part = {}
    for v in sorted(side):
        parts = profile[v]
        if v not in poles:
            part[v] = parts
            continue
        negative, positive = parts if len(parts) == 2 else ((), parts[0])
        negative = tuple(u for u in negative if u in side)
        positive = tuple(u for u in positive if u in side)
        assert len(negative)+len(positive) == 2
        other = poles[1-poles.index(v)]
        part[v] = (negative, positive+(other,)) if negative else (positive+(other,),)
    return part


def normalized_side(poles, profile, side, lines):
    p = meet(lines, *poles)
    offsets = []
    for v, other in (poles, poles[::-1]):
        ax = axis(lines[v])
        blocks = side[v]
        if len(blocks) == 1:
            coord = min(meet(lines, v, u)[ax] for u in blocks[0])-1
        else:
            left, right = [sorted(meet(lines, v, u)[ax] for u in block)
                           for block in blocks]
            if left[-1] < right[0]:
                coord = (left[-1]+right[0])/2
            else:
                assert right[-1] < left[0]
                coord = (right[-1]+left[0])/2
        q = point_at(lines[v], ax, coord)
        assert q != p
        offsets.append((q[0]-p[0], q[1]-p[1]))
    ex, ey = offsets
    assert ex[0]*ey[1]-ex[1]*ey[0]
    result = {v: (a*ex[0]+b*ex[1], a*ey[0]+b*ey[1], a*p[0]+b*p[1]+c)
              for v, (a, b, c) in lines.items() if v not in poles}
    result |= {poles[0]: (Q(0), Q(1), Q(0)), poles[1]: (Q(1), Q(0), Q(0))}
    assert pole_state_valid(profile, poles, result, side)
    return result


def pole_state_valid(profile, poles, layout, side):
    for ax, v in enumerate(poles):
        negative, positive = profile[v] if len(profile[v]) == 2 else ((), profile[v][0])
        if any(meet(layout, v, u)[ax] <= 1 for u in negative if u in side):
            return False
        if any(meet(layout, v, u)[ax] >= 1 for u in positive if u in side):
            return False
    return True


def join(profile, poles, parts, layouts):
    sides = [normalized_side(poles, profile, part, layout)
             for part, layout in zip(parts, layouts, strict=True)]
    joined = sides[0] | sides[1]
    free = sorted(set(joined)-set(poles))
    target = {v: (Q(i), Q(-1), Q(i*i)) for i, v in enumerate(free, 1)}
    for k in count(0):
        t = Q(0) if k == 0 else Q(1, 2**k)
        trial = joined | {v: tuple(a+(b-a)*t for a, b in zip(joined[v], target[v],
                                                           strict=True)) for v in free}
        if (generic(trial) and orders_valid(profile, trial) and
                pole_state_valid(profile, poles, trial, trial)):
            return trial, k


def compact(profile, lines):
    """Re-encode a verified layout on a dyadic grid before the next move."""
    unit = {v: tuple(x/max(map(abs, row)) for x in row) for v, row in lines.items()}
    for bits in count(12, 4):
        den = 2**bits
        trial = {v: tuple(Q(round(x*den), den) for x in row) for v, row in unit.items()}
        if generic(trial) and orders_valid(profile, trial):
            return trial, bits


K4 = FIVE["labelled_catalogue"](FIVE["rational_catalogue"](4))


def construct(profile, steps=None):
    if steps is None:
        steps = Counter()
    vertices = sorted(profile)
    edges = CORE["contacts"](profile)
    steps["nodes"] += 1
    if len(profile) == 4:
        for slopes, offsets in K4.values():
            lines = {v: (Q(s), Q(-1), Q(b)) for v, s, b in
                     zip(vertices, slopes, offsets, strict=True)}
            if generic(lines) and orders_valid(profile, lines):
                steps["K4"] += 1
                return lines
        raise AssertionError("missing K4 split")
    if cut := pair_cut(vertices, edges):
        poles, sides = cut
        assert contact(*poles) not in edges
        parts = [augmented_profile(profile, poles, side) for side in sides]
        assert all(is_circuit(sorted(part), CORE["contacts"](part)) for part in parts)
        lines, retries = join(profile, poles, parts, [construct(p, steps) for p in parts])
        steps["two_sums"] += 1
        steps["max_join_halvings"] = max(steps["max_join_halvings"], retries)
        lines, bits = compact(profile, lines)
        steps["max_reencoding_bits"] = max(steps["max_reencoding_bits"], bits)
        return lines
    for v in vertices:
        neighbors = sorted(u for part in profile[v] for u in part)
        if len(neighbors) != 3:
            continue
        for a, b in combinations(neighbors, 2):
            if contact(a, b) in edges:
                continue
            c, = set(neighbors)-{a, b}
            reduced = {u: parts for u, parts in profile.items() if u != v}
            for u, w in ((a, b), (b, a), (c, None)):
                reduced[u] = remove_contact(profile[u], v, w)
            if is_circuit(sorted(reduced), CORE["contacts"](reduced)):
                lines, retries = insert(profile, reduced, construct(reduced, steps), v, a, b, c)
                steps["extensions"] += 1
                steps["max_pivot_halvings"] = max(steps["max_pivot_halvings"], retries)
                lines, bits = compact(profile, lines)
                steps["max_reencoding_bits"] = max(steps["max_reencoding_bits"], bits)
                return lines
    raise AssertionError("no inverse circuit move")


def options(neighbors):
    row = tuple(sorted(neighbors))
    if len(row) == 3:
        return [(row,)] + [((u,), tuple(w for w in row if w != u)) for u in row]
    if len(row) == 4:
        return [(row,)] + [((row[0], u), tuple(w for w in row[1:] if w != u))
                           for u in row[1:]]
    return [(row,)]


def random_profile(graph, rng):
    return {u: rng.choice(options(graph[u])) for u in sorted(graph)}


def extension_family(n, rng):
    edges = set(combinations(range(4), 2))
    for v in range(4, n):
        graph = adjacency(range(v), edges)
        c = rng.choice([u for u in graph if len(graph[u]) == 3])
        a, b = rng.choice([e for e in sorted(edges) if c not in e])
        edges.remove((a, b))
        edges |= {contact(v, u) for u in (a, b, c)}
    return edges


def two_sum_family(n):
    assert n >= 4 and n % 2 == 0
    edges = set(combinations(range(4), 2))
    x, y = 2, 3
    for a in range(4, n, 2):
        b = a+1
        edges.remove((x, y))
        edges |= {(x, a), (x, b), (y, a), (y, b), (a, b)}
        x, y = a, b
    return edges


def subset_check(vertices, edges):
    e = set(edges)
    counts = [(len(s), sum(uv in e for uv in combinations(s, 2)))
              for k in range(1, len(vertices)+1) for s in combinations(vertices, k)]
    return (all(m <= 2*k-2 for k, m in counts),
            len(vertices) >= 4 and len(e) == 2*len(vertices)-2 and
            all(m <= 2*k-3 for k, m in counts if 2 <= k < len(vertices)))


def replay():
    rng = Random(180353)
    exact_layouts = Counter()
    literal_count = 0

    def check(profile):
        nonlocal literal_count
        assert is_circuit(sorted(profile), CORE["contacts"](profile))
        lines = construct(profile, exact_layouts)
        assert generic(lines) and orders_valid(profile, lines)
        result = GEO["literal"](profile, lines)
        literal_count += result["literal_pairs"]
        return result | {"max_coefficient_bits": max(
            max(x.numerator.bit_length(), x.denominator.bit_length())
            for row in lines.values() for x in row)}

    for blocks in product(*(options(set(range(4))-{v})[1:] for v in range(4))):
        check(dict(enumerate(blocks)))
    diamond = adjacency(range(6), two_sum_family(6))
    for x_blocks, y_blocks in product(options(diamond[2]), options(diamond[3])):
        profile = random_profile(diamond, rng) | {2: x_blocks, 3: y_blocks}
        check(profile)
    samples = {}
    for name, family, sizes in (("extensions", extension_family, (5, 8, 13, 20, 28)),
                                 ("two-sums", two_sum_family, (8, 14, 22, 30))):
        for n in sizes:
            edges = sorted(family(n, rng) if name == "extensions" else family(n))
            graph = adjacency(range(n), edges)
            rows = [check(random_profile(graph, rng)) for _ in range(3)]
            samples[f"{name}-{n}"] = rows[-1] | {
                "profiles_checked": len(rows), "edges": edges,
            }

    comparisons = 0
    for n in range(1, 9):
        for _ in range(30):
            graph = defaultdict(set)
            edges = list(combinations(range(n), 2))
            rng.shuffle(edges)
            selected = []
            for u, v in edges[:rng.randrange(len(edges)+1)]:
                if len(graph[u]) < 4 and len(graph[v]) < 4:
                    graph[u].add(v)
                    graph[v].add(u)
                    selected.append((u, v))
            sparse, circuit = subset_check(list(range(n)), selected)
            assert (density_witness(list(range(n)), selected) is None) == sparse
            assert is_circuit(list(range(n)), selected) == circuit
            comparisons += 1
    dense = [e for e in combinations(range(5), 2) if e != (0, 1)]
    padded = dense + [(0, 5), (5, 6), (6, 7), (7, 8)]
    assert density_witness(list(range(9)), padded) == list(range(5))
    assert len(padded) <= 2*9-2
    return {"base_profiles": 81, "two_sum_pole_controls": 16,
            "constructed_layouts": 81+16+sum(row["profiles_checked"] for row in samples.values()),
            "literal_point_segment_checks": literal_count,
            "layout_steps": dict(exact_layouts), "subset_cut_comparisons": comparisons,
            "negative_density_control": {"edges": padded, "violating_set": list(range(5))},
            "samples": samples}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2, sort_keys=True))
