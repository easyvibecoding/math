"""Exact contact-abscissa closure, and geometric lifting for rank-four profiles."""

import argparse
from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, count, product
import json
from pathlib import Path
from random import Random
import runpy


HERE = Path(__file__).resolve().parent
GEOMETRY = runpy.run_path(str(HERE.parent / "fixed-free-layouts" / "replay.py"))
ELIMINATION = runpy.run_path(
    str(HERE.parent / "shared-subdivision" / "anchored-smoothing-replay.py")
)
reduce_rows = ELIMINATION["reduce_rows"]
kernel_direction = ELIMINATION["kernel_direction"]


def contact(u, v):
    return min(u, v), max(u, v)


def contacts(profile):
    return sorted({contact(u, v) for u, blocks in profile.items()
                   for block in blocks for v in block})


def coordinates(lines, edges):
    result = {}
    for u, v in edges:
        a, b, _ = lines[u]
        c, d, _ = lines[v]
        if a*d == b*c:
            return None
        result[u, v] = GEOMETRY["meeting"](lines, u, v)[0]
    return result


def separates(profile, times):
    for v, groups in profile.items():
        if len(groups) != 2:
            continue
        a, b = [[times[contact(v, w)] for w in block] for block in groups]
        if not (max(a) < min(b) or max(b) < min(a)):
            return False
    return True


def clearance(profile, times):
    return min((abs(times[contact(v, u)]-times[contact(v, w)])
                for v, blocks in profile.items() if len(blocks) == 2
                for u in blocks[0] for w in blocks[1]), default=Q(1))


def pinned_rows(group, times):
    index = {v: 2*k for k, v in enumerate(group[1:])}
    members = set(group)
    size = 2*len(index)
    rows = []
    for (u, v), time in sorted(times.items()):
        if u not in members or v not in members:
            continue
        row = [Q(0)]*size
        for w, sign in ((u, 1), (v, -1)):
            if w in index:
                i = index[w]
                row[i], row[i+1] = sign*time, Q(sign)
        rows.append(row)
    return size, rows


def kernel_partition(vertices, times):
    """Return normalized kernel levels or a full-rank induced subgraph."""
    agenda = deque([(tuple(vertices), 0)])
    levels = []
    while agenda:
        group, depth = agenda.popleft()
        if len(group) == 1:
            continue
        size, rows = pinned_rows(group, times)
        pivots = reduce_rows(rows) if rows else {}
        if len(pivots) == size:
            return None, {"supports": group, "pinned_rank": size}
        vector = kernel_direction(pivots, [], size)
        bound = max(map(abs, vector))
        vector = [Q(0), Q(0), *(x/bound for x in vector)]
        values = dict(zip(group, zip(vector[::2], vector[1::2], strict=True),
                          strict=True))
        families = defaultdict(list)
        for v, coeff in values.items():
            families[coeff].append(v)
        assert len(families) > 1
        levels.append((depth, len(pivots), values))
        for family in families.values():
            agenda.append((tuple(family), depth+1))
    return levels, None


def close_layout(profile, times, error):
    """Decide closure membership for rational abscissas, then lift within error."""
    assert error > 0 and set(times) == set(contacts(profile))
    assert separates(profile, times)
    error = min(error, clearance(profile, times)/4)
    levels, failure = kernel_partition(sorted(profile), times)
    if failure:
        return None, failure

    spread = min((abs(values[u][0]-values[v][0])
                  for _, _, values in levels for u, v in times
                  if u in values and v in values and values[u] != values[v]),
                 default=Q(1))
    span = max(map(abs, times.values()), default=Q(0))
    step = min(Q(1, 4), spread/16, spread*error/(32*(1+span)))
    coeff = {v: (Q(0), Q(0)) for v in profile}
    for depth, _, values in levels:
        weight = step**depth
        for v, (a, b) in values.items():
            slope, offset = coeff[v]
            coeff[v] = slope+weight*a, offset+weight*b
    lines = {v: (a, Q(-1), b) for v, (a, b) in coeff.items()}
    actual = coordinates(lines, times)
    assert actual is not None and all(abs(actual[e]-t) < error/2
                                         for e, t in times.items())

    target = {v: (Q(i), Q(-1), Q(i*i)) for i, v in enumerate(sorted(profile), 1)}
    for exp in count(0):
        if exp:
            eps = Q(1, 2**exp)
            drawn = {v: tuple(a+(b-a)*eps for a, b in zip(lines[v], target[v],
                                                        strict=True))
                     for v in profile}
        else:
            drawn = lines
        actual = coordinates(drawn, times)
        if (actual is not None and separates(profile, actual)
                and all(abs(actual[e]-t) < error for e, t in times.items())
                and GEOMETRY["generic"](drawn)):
            return drawn, {"level_sizes": [len(group) for _, _, group in levels],
                           "pinned_ranks": [rank for _, rank, _ in levels],
                           "regularization_halvings": exp}


def topological(vertices, arcs):
    outgoing = defaultdict(list)
    incoming = dict.fromkeys(vertices, 0)
    for u, v in arcs:
        outgoing[u].append(v)
        incoming[v] += 1
    todo = deque(sorted(v for v in vertices if not incoming[v]))
    order = []
    while todo:
        u = todo.popleft()
        order.append(u)
        for v in outgoing[u]:
            incoming[v] -= 1
            if not incoming[v]:
                todo.append(v)
    return order if len(order) == len(incoming) else None


def monochrome_free_colors(components, component, mixed):
    """Use the degree-two reduction; search only a saturated quotient in this replay."""
    successors = defaultdict(set)
    predecessors = defaultdict(set)
    for u, v in mixed:
        a, b = component[u], component[v]
        if a != b:
            successors[a].add(b)
            predecessors[b].add(a)
    active = set(components)
    peeled = []
    while active:
        for v in sorted(active):
            out = successors[v] & active
            inc = predecessors[v] & active
            if min(len(out), len(inc)) < 2:
                near = out if len(out) < 2 else inc
                peeled.append((v, next(iter(near), None)))
                active.remove(v)
                break
        else:
            break
    signs = {}
    odd = 0
    remaining = active.copy()
    while remaining:
        start = min(remaining)
        weak, stack = {start}, [start]
        while stack:
            u = stack.pop()
            for v in ((successors[u] | predecessors[u]) & active)-weak:
                weak.add(v)
                stack.append(v)
        remaining -= weak
        if len(weak) % 2 and all(successors[v] & weak == predecessors[v] & weak
                                 for v in weak):
            odd += 1
            order = [start]
            while True:
                options = (successors[order[-1]] & weak)-set(order)
                if not options:
                    break
                order.append(min(options))
            assert set(order) == weak
            signs.update({v: (-1)**i for i, v in enumerate(order)})
            continue
        keys = sorted(weak)
        local = [(v, w) for v in keys for w in successors[v] & weak]
        for pattern in product((-1, 1), repeat=len(keys)-1):
            trial = dict(zip(keys, (1, *pattern), strict=True))
            same = [(v, w) for v, w in local if trial[v] == trial[w]]
            if topological(keys, same) is not None:
                signs.update(trial)
                break
        else:
            raise AssertionError("missing directed Brooks coloring")
    for v, neighbor in reversed(peeled):
        signs[v] = -signs[neighbor] if neighbor is not None else 1
    return {v: signs[c] for v, c in component.items()}, odd


def static_times(profile, tied=()):
    """Construct a strict block assignment allowing specified contacts tied at zero."""
    edges = contacts(profile)
    tied = set(tied)
    assert tied <= set(edges)
    roles = {}
    for v, groups in profile.items():
        if len(groups) != 2:
            continue
        touched = [i for i, block in enumerate(groups)
                   if any(contact(v, w) in tied for w in block)]
        if len(touched) > 1:
            return None, {}
        first = touched[0] if touched else 0
        roles[v] = {w: i == first for i, block in enumerate(groups) for w in block}

    parent = {v: v for v in roles}

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    mixed = []
    for u, v in edges:
        if u not in roles or v not in roles:
            continue
        a, b = roles[u][v], roles[v][u]
        if not a and not b:
            parent[root(u)] = root(v)
        elif a != b:
            mixed.append((v, u) if a else (u, v))
    component = {v: root(v) for v in roles}
    signs, odd = monochrome_free_colors(set(component.values()), component, mixed)
    same = [(u, v) for u, v in mixed if signs[u] == signs[v]]
    order = topological(roles, same)
    assert order is not None
    thresholds = {v: signs[v]*(i+2) for i, v in enumerate(order)}

    values = {}
    for u, v in edges:
        if (u, v) in tied:
            values[u, v] = Q(0)
            continue
        low, high = [], []
        for a, b in ((u, v), (v, u)):
            if a in roles:
                threshold = thresholds[a]
                bucket = high if roles[a][b] == (threshold > 0) else low
                bucket.append(threshold)
        if low and high:
            assert max(low) < min(high)
            values[u, v] = Q(max(low)+min(high), 2)
        elif low:
            values[u, v] = Q(max(low)+1)
        elif high:
            values[u, v] = Q(min(high)-1)
        else:
            values[u, v] = Q(0)
    assert separates(profile, values) and all(not values[e] for e in tied)
    return values, {"odd_symmetric_quotients": odd}


def fit_sparse(profile, mixed_times, rng):
    """Pick generic directions near supplied strict block labels for these fixtures."""
    edges = contacts(profile)
    m = len(edges)
    occupied = sorted(set(mixed_times.values()))
    gap = min((b-a for a, b in zip(occupied, occupied[1:])), default=Q(1))
    grid = 8*(len(profile)+1)**3
    for attempt in range(1, 97):
        labels = {e: mixed_times[e]+gap*Q(rng.randrange(1, grid), 4*grid)
                  for e in edges}
        if len(set(labels.values())) != m:
            continue
        gap = min((abs(a-b) for a, b in combinations(labels.values(), 2)), default=Q(1))
        draw, record = close_layout(profile, labels, gap/4)
        if draw is not None:
            got = coordinates(draw, labels)
            assert sorted(labels, key=labels.get) == sorted(got, key=got.get)
            return draw, record | {"sample_attempts": attempt}
    raise AssertionError("fixture did not find a generic sample")


def example_profile(vertices, edges, rng=None):
    out = {v: [] for v in vertices}
    for u, v in edges:
        out[u].append(v)
        out[v].append(u)
    for v, neighbors in out.items():
        neighbors.sort()
        if rng:
            rng.shuffle(neighbors)
        if rng and len(neighbors) >= 3:
            out[v] = (tuple(neighbors[:2]), tuple(neighbors[2:]))
        else:
            out[v] = (tuple(neighbors),)
    return out


def torus(side):
    return sorted({contact(y*side+x, y*side+(x+1) % side)
                   for x, y in product(range(side), repeat=2)}
                  | {contact(y*side+x, ((y+1) % side)*side+x)
                     for x, y in product(range(side), repeat=2)})


def compact_record(profile, draw, record):
    return record | GEOMETRY["literal"](profile, draw)


def tree_determinant(vertices, times):
    size, rows = pinned_rows(vertices, times)
    assert len(rows) == size
    value = Q(1)
    for col in range(size):
        pivot = next((j for j in range(col, size) if rows[j][col]), None)
        if pivot is None:
            return Q(0)
        if pivot != col:
            rows[col], rows[pivot] = rows[pivot], rows[col]
            value = -value
        scale = rows[col][col]
        value *= scale
        for j in range(col+1, size):
            if rows[j][col]:
                factor = rows[j][col]/scale
                for k in range(col+1, size):
                    rows[j][k] -= factor*rows[col][k]
    return value


def sign_root(vertices, comparisons, a, b):
    """A rational circuit zero between opposite signs in one order chamber."""
    order = topological(a, comparisons)
    assert order is not None
    assert all(a[e] < a[f] and b[e] < b[f] for e, f in comparisons)
    first, last = tree_determinant(vertices, a), tree_determinant(vertices, b)
    assert first*last < 0
    current, value = a.copy(), first
    moves = ([(e, min(a[e], b[e])) for e in order]
             + [(e, b[e]) for e in reversed(order)])
    for i, (edge, stop) in enumerate(moves, 1):
        start, current[edge] = current[edge], stop
        assert all(current[e] < current[f] for e, f in comparisons)
        new_value = tree_determinant(vertices, current)
        if not new_value or new_value*value < 0:
            current[edge] = start+(stop-start)*(-value)/(new_value-value)
            assert all(current[e] < current[f] for e, f in comparisons)
            assert not tree_determinant(vertices, current)
            return current, {"moves": i, "endpoint_values": [str(first), str(last)]}
        value = new_value
    raise AssertionError("opposite signs did not give a circuit zero")


def rank_crosscheck(rng):
    counts = {"feasible": 0, "infeasible": 0}
    for n in range(3, 8):
        for repeat in range(24):
            degree = [0]*n
            edges = []
            candidates = list(combinations(range(n), 2))
            rng.shuffle(candidates)
            for u, v in candidates:
                if degree[u] < 4 and degree[v] < 4 and rng.randrange(8) < 4+repeat%5:
                    edges.append((u, v))
                    degree[u] += 1
                    degree[v] += 1
            labels = {e: Q(rng.randrange(-5, 6)) for e in sorted(edges)}
            _, bad = kernel_partition(range(n), labels)
            full_rank = []
            for size in range(2, n+1):
                for group in combinations(range(n), size):
                    width, rows = pinned_rows(group, labels)
                    if len(rows) >= width and len(reduce_rows(rows)) == width:
                        full_rank.append(group)
            assert bool(bad) == bool(full_rank)
            if bad:
                assert bad["supports"] in full_rank
            counts["infeasible" if bad else "feasible"] += 1
    return counts


def fixtures():
    rng = Random(790213)
    report = {}
    sparse = {}
    for size in (4, 5, 7):
        full = torus(size)
        removed = {(0, 1), (2, 3), (size, size+1)}
        assert removed <= set(full)
        profile = example_profile(range(size**2), set(full)-removed, rng)
        tentative, extra = static_times(profile)
        draw, info = fit_sparse(profile, tentative, rng)
        assert info["pinned_ranks"] == [2*size**2-3]
        sparse[size] = compact_record(profile, draw, info | extra)
    report["deleted_tori"] = sparse

    # A legitimate tied order requires two coefficient levels and cannot be
    # fitted by one exact choice of nonparallel lines.
    profile = {0: ((1, 2), (3,)), 1: ((0, 2), (3,)),
               2: ((0, 1), (3,)), 3: ((0, 1), (2,))}
    tied = {(0, 1): Q(0), (0, 2): Q(0), (1, 2): Q(0),
            (0, 3): Q(1), (1, 3): Q(1), (2, 3): Q(2)}
    draw, info = close_layout(profile, tied, Q(1, 64))
    assert draw is not None and info["level_sizes"] == [4, 2]
    report["necessary_refinement"] = compact_record(profile, draw, info)

    # The whole graph has a nontranslation kernel from its pendant support.
    # Its K4 alone has no such kernel at these abscissas.
    profile = example_profile(range(5), [*combinations(range(4), 2), (3, 4)])
    impossible = dict(zip(contacts(profile), map(Q, (1, 2, 3, 4, 5, 7, 8)), strict=True))
    _, failure = close_layout(profile, impossible, Q(1, 100))
    assert failure == {"supports": (0, 1, 2, 3), "pinned_rank": 6}
    report["hidden_full_rank_subset"] = failure

    arcs = ((0, 2), (2, 4), (4, 0), (1, 5), (5, 3), (3, 1))
    parent = (1, 0, 3, 2, 5, 4)
    profile = {v: ((next(u for u, w in arcs if w == v),),
                   (parent[v], next(w for u, w in arcs if u == v)))
               for v in range(6)}
    values, extra = static_times(profile)
    assert extra["odd_symmetric_quotients"] == 1
    draw, info = fit_sparse(profile, values, rng)
    report["odd_symmetric_quotient"] = compact_record(profile, draw, info | extra)

    # Both halves are Laman-sparse, and the two cross edges use one block.
    # Put the halves on distinct prototype affine functions meeting at zero.
    profile = example_profile(range(8), [
        (u+k, v+k) for k in (0, 4) for u, v in combinations(range(4), 2)
        if (u, v) != (0, 1)
    ] + [(0, 4), (1, 5)])
    for v, w in ((0, 4), (4, 0), (1, 5), (5, 1)):
        profile[v] = ((w,), tuple(a for a in profile[v][0] if a != w))
    cross = {(0, 4), (1, 5)}
    times, extra = static_times(profile, cross)
    draw, info = close_layout(profile, times, Q(1, 64))
    assert draw is not None
    report["tied_sparse_cut"] = compact_record(profile, draw, info | extra)

    vertices = tuple(range(4))
    base = {(0, 1): Q(1), (0, 2): Q(-1), (0, 3): Q(-1, 7),
            (1, 2): Q(-2), (1, 3): Q(-1, 3), (2, 3): Q(1, 2)}
    keys = sorted(base, key=base.get)
    a = base | {(0, 1): Q(9, 10)}
    b = {e: t+Q(1, 50) for e, t in (base | {(0, 1): Q(11, 10)}).items()}
    root, search = sign_root(vertices, list(zip(keys, keys[1:])), a, b)
    profile = example_profile(vertices, base)
    error = min(root[f]-root[e] for e, f in zip(keys, keys[1:]))/4
    draw, info = close_layout(profile, root, error)
    assert draw is not None
    actual = coordinates(draw, edges=keys)
    assert sorted(actual, key=actual.get) == keys
    report["circuit_sign_certificate"] = compact_record(profile, draw, info | search) | {
        "zero": [str(root[e]) for e in sorted(root)]}

    # Stronger than failure at a particular threshold. Every binary weak
    # assignment in this oriented chamber has a zero determinant.
    profile = {0: ((1,), (2, 3)), 1: ((0,), (2, 3)),
               2: ((0,), (1, 3)), 3: ((0,), (1, 2))}
    edges = contacts(profile)
    comparisons = [(contact(v, u), contact(v, w))
                   for v, blocks in profile.items() for u in blocks[0] for w in blocks[1]]
    binary = [dict(zip(edges, map(Q, word), strict=True))
              for word in product((0, 1), repeat=len(edges))
              if all(word[edges.index(e)] <= word[edges.index(f)]
                     for e, f in comparisons)]
    assert all(not tree_determinant(vertices, labels) for labels in binary)
    a, b = [dict(zip(edges, map(Q, word), strict=True))
            for word in ((0, 20, 21, 22, 23, 24), (0, 1, 5, 6, 7, 8))]
    root, search = sign_root(vertices, list(zip(edges, edges[1:])), a, b)
    error = min(root[f]-root[e] for e, f in zip(edges, edges[1:]))/4
    draw, info = close_layout(profile, root, error)
    assert draw is not None
    actual = coordinates(draw, edges)
    assert sorted(actual, key=actual.get) == edges
    report["binary_assignments_miss_both_signs"] = compact_record(
        profile, draw, info | search) | {"weak_binary_assignments": len(binary),
                                      "zero": [str(root[e]) for e in edges]}
    report["all_induced_sets_crosscheck"] = rank_crosscheck(rng)
    return report


def read_input(data):
    if not data["blocks"]:
        raise ValueError("expected at least one support")
    profile = dict(enumerate(data["blocks"]))
    for u, blocks in profile.items():
        neighbors = [v for block in blocks for v in block]
        if (len(blocks) not in (1, 2) or len(neighbors) > 4
                or len(set(neighbors)) != len(neighbors)
                or (len(blocks) == 2 and any(not 1 <= len(b) <= 2 for b in blocks))):
            raise ValueError(f"invalid blocks on support {u}")
        for v in neighbors:
            if (v not in profile or u == v
                    or not any(u in block for block in profile[v])):
                raise ValueError(f"contact {u},{v} is not a symmetric simple edge")
    labels = data["abscissas"]
    times = {contact(u, v): Q(t) for u, v, t in labels}
    error = Q(data["error"])
    if len(labels) != len(times) or set(times) != set(contacts(profile)):
        raise ValueError("provide each marked contact exactly once")
    if error <= 0 or not separates(profile, times):
        raise ValueError("expected positive error and strict cross-block separation")
    return profile, times, error


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path,
                        help="JSON with blocks by support, abscissas [u,v,value], and error")
    args = parser.parse_args()
    if not args.input:
        answer = fixtures()
    else:
        profile, times, error = read_input(json.loads(args.input.read_text()))
        line, certificate = close_layout(profile, times, error)
        answer = {"closure_feasible": line is not None, "certificate": certificate}
        if line is not None:
            answer["lines"] = {v: list(map(str, coeff)) for v, coeff in line.items()}
            answer.update(GEOMETRY["literal"](profile, line))
    print(json.dumps(answer, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
