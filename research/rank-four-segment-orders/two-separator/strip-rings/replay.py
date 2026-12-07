"""Build exact paired-cycle layouts with the two-direction normalization."""

from fractions import Fraction as F
from heapq import heapify, heappop, heappush
from itertools import count, product
from pathlib import Path
import json
import random
import runpy


HERE = Path(__file__).resolve().parent
G = runpy.run_path(str(HERE.parents[1] / "fixed-free-layouts" / "replay.py"))
NONMIXED = 2
LAYERS = ((2, 2), (0, 0), (0, 2), (2, 0))


def normalize(profile):
    """Choose rail labels and at most one nonparallel pair."""
    n = len(profile)
    if n % 2 or n < 8 or any(len(set(row) - {NONMIXED}) > 1 for row in profile):
        raise ValueError("an even cycle of at least eight compatible layers is required")
    flips = [0] * n
    defect = None
    reversed_at = None
    for parity in (0, 1):
        targets = [(parity + 2*j + 1) % n for j in range(n//2)]
        bits = [next((b for b in profile[i] if b != NONMIXED), None) for i in targets]
        parity_sum = sum(b for b in bits if b is not None) % 2
        if parity_sum and None not in bits:
            possible = [j for j in range(parity, n, 2) if profile[j] == (2, 2)]
            if not possible and all(row != (2, 2) for row in profile):
                possible = [j for j in range(parity, n, 2) if NONMIXED not in profile[j]
                            and any(NONMIXED in profile[(j+s)%n] for s in (-1, 1))]
            if not possible or n < 10 or defect is not None:
                raise ValueError("inconsistent parity for rail normalization")
            defect = possible[0]
            reversed_at = (defect+1) % n
        if None in bits:
            bits[bits.index(None)] = parity_sum
        for i, bit in zip(targets, bits, strict=True):
            flips[(i+1) % n] = flips[(i-1) % n] ^ (bit or 0) ^ int(i == reversed_at)
    rows = [tuple(profile[i][r ^ flips[i]] for r in (0, 1)) for i in range(n)]
    assert all(bit == NONMIXED or bit == (flips[(i-1)%n] ^ flips[(i+1)%n] ^ int(i == reversed_at))
               for i, row in enumerate(rows) for bit in row)
    return flips, [tuple(b if b == NONMIXED else 0 for b in row) for row in rows], defect, reversed_at


def intervals(targets):
    """Choose adjacent interval overlap, separation, or exact touching."""
    n = len(targets)
    touch = [i for i, row in enumerate(targets) if row[0] != row[1]]
    overlap = [i for i, row in enumerate(targets) if row == (0, 0)]
    disjoint = [i for i, row in enumerate(targets) if row == (2, 2)]
    widths = [1] * n
    distances = [F(0)] * n
    if len(touch) == n:
        pattern = [1] * (n - 2) + [-1, -1]
        align = tuple(1 if row[0] == 0 else -1 for row in targets)
        for i in range(n):
            directions = pattern[i:] + pattern[:i]
            requirements = {a*b for a, b in zip(directions, align, strict=True)}
            if len(requirements) == 2:
                break
        else:
            raise AssertionError("two excluded rotations cannot cover the cycle")
        pair = [directions[i-1] + directions[i] for i in range(n)]
        widths = [pair.count(-2) if sign == 2 else pair.count(2) if sign == -2 else 1
                  for sign in pair]
        distances = [F(directions[i] * (widths[i] + widths[(i+1)%n])) for i in range(n)]
    elif len(disjoint) >= 2:
        for i in touch:
            distances[i] = F(2)
        for i in disjoint[:-2]:
            distances[i] = F(3)
        remainder = sum(distances)
        distances[disjoint[-2]], distances[disjoint[-1]] = F(3), -3-remainder
    elif disjoint:
        for i in touch:
            distances[i] = F(2)
        for i in overlap:
            distances[i] = F(1)
        distances[disjoint[0]] = -sum(distances)
    elif len(overlap) == 1 and len(touch) % 2:
        i = overlap[0]
        last = (i-1)%n
        # All touches except the last are positive. Increase the half width
        # where that last touch meets the unique overlap.
        for j in touch:
            distances[j] = F(2)
        const = sum(distances) - 3
        widths[i] = int(const) + 1
        distances[last] = -F(widths[last] + widths[i])
        distances[i] = -sum(distances)
    else:
        for index, i in enumerate(touch):
            distances[i] = F(2 if index % 2 == 0 else -2)
        for i in overlap:
            distances[i] = -F(2, len(overlap)) if len(touch) % 2 else F(0)
    return centers_from_steps(targets, widths, distances)


def centers_from_steps(rows, widths, distances):
    n = len(rows)
    centers = [F(0)]
    for d in distances[:-1]:
        centers.append(centers[-1] + d)
    assert sum(distances) == 0 and min(widths) >= 0
    touches = {}
    for i, row in enumerate(rows):
        span = widths[i] + widths[(i+1)%n]
        d = abs(distances[i])
        assert (d < span if row == (0, 0) else d > span if row == (2, 2) else d == span)
        if row[0] != row[1]:
            assert span > 0
            touches[i] = 1 if distances[i] > 0 else -1
    return centers, widths, touches


def zero_band(rows, zero):
    """Allow one width zero when the required edges only overlap or touch."""
    n = len(rows)
    touch = [i for i, row in enumerate(rows) if row[0] != row[1]]
    overlap = [i for i, row in enumerate(rows) if row == (0, 0)]
    assert n >= 5 and len(touch)+len(overlap) == n
    signs = [0] * n
    if not overlap:
        base = [1] * (n-2) + [-1, -1]
        aligned = [1 if row[0] == 0 else -1 for row in rows]
        for i in range(n):
            trial = base[i:] + base[:i]
            coefs = {trial[j-1]+trial[j] for j in range(n) if j != zero}
            if {2, -2} <= coefs and len({a*s for a, s in zip(aligned, trial, strict=True)}) == 2:
                signs = trial
                break
        else:
            raise AssertionError("at most four rotations were excluded")
    elif touch:
        runs = [[]]
        for j in range(1, n+1):
            i = (overlap[0]+j) % n
            if i in touch:
                runs[-1].append(i)
            elif runs[-1]:
                runs.append([])
        runs.pop()
        for i in touch:
            signs[i] = 1
        if len(runs) > 1:
            for i in runs[1]:
                signs[i] = -1
        elif len(touch) > 1:
            start, last = runs[0][0], runs[0][-1]
            signs[last] = -1
            if len(touch) >= 3 and (last+1)%n == zero:
                signs[runs[0][-2]] = -1
            assert start != last
    coefs = [signs[i-1]+signs[i] for i in range(n)]
    positive = [j for j in range(n) if j != zero and coefs[j] > 0]
    negative = [j for j in range(n) if j != zero and coefs[j] < 0]
    widths = [int(j != zero) for j in range(n)]
    if positive and negative:
        for j in positive:
            widths[j] = -sum(coefs[i] for i in negative)
        for j in negative:
            widths[j] = sum(coefs[i] for i in positive)
    capacities = [widths[i]+widths[(i+1)%n] for i in range(n)]
    distances = [F(signs[i]*capacities[i]) for i in range(n)]
    left = sum(distances)
    if left:
        capacity = sum(capacities[i] for i in overlap)
        assert abs(left) < capacity
        for i in overlap:
            distances[i] = -left*F(capacities[i], capacity)
    return centers_from_steps(rows, widths, distances)


def staggered_overlap(rows, edge, direction):
    """Stagger two unit-width intervals on a specified overlap edge."""
    n = len(rows)
    assert n >= 5 and rows[edge] == (0, 0) and all(row != (2, 2) for row in rows)
    touch = [i for i, row in enumerate(rows) if row[0] != row[1]]
    overlap = [i for i, row in enumerate(rows) if row == (0, 0) and i != edge]
    widths = [F(1)] * n
    distances = [F(0)] * n
    distances[edge] = F(direction, 2)
    if overlap:
        for j, i in enumerate(touch):
            distances[i] = F(-2*direction if j % 2 == 0 else 2*direction)
        left = sum(distances)
        for i in overlap:
            distances[i] = -left/len(overlap)
    else:
        ordered = [(edge+j) % n for j in range(1, n)]
        signs = [1, 1, -1, -1] + [1]*(n-5)
        slack = -distances[edge]-2*sum(signs)
        adjust = ordered[1] if slack >= 0 else ordered[3]
        widths[adjust] += abs(slack)/2
        for i, sign in zip(ordered, signs, strict=True):
            distances[i] = sign*(widths[i]+widths[(i+1)%n])
    return centers_from_steps(rows, widths, distances)


def slope_coordinates(n, requirements):
    edges = [[] for _ in range(n)]
    incoming = [0] * n
    for i, direction in requirements.items():
        u, v = i, (i+1)%n
        if direction < 0:
            u, v = v, u
        edges[u].append(v)
        incoming[v] += 1
    available = [i for i, k in enumerate(incoming) if not k]
    heapify(available)
    value = [0] * n
    for j in range(n):
        assert available
        u = heappop(available)
        value[u] = j + 1
        for v in edges[u]:
            incoming[v] -= 1
            if not incoming[v]:
                heappush(available, v)
    return value


def offset_coordinates(n, required):
    edges = [[] for _ in range(2*n)]
    for u, v, d in required:
        edges[u].append((v, d))
        edges[v].append((u, -d))
    value = [None] * (2*n)
    for i in range(2*n):
        if value[i] is not None:
            continue
        value[i] = F(0)
        pending = [(i, -1)]
        for u, parent in pending:
            for v, d in edges[u]:
                if v == parent:
                    continue
                assert value[v] is None, "touch endpoints must form a forest"
                value[v] = value[u] + d
                pending.append((v, u))
    return [(value[2*i], value[2*i+1]) for i in range(n)]


def per_cycle(rows, zero=None, stagger=None):
    if stagger is not None:
        centers, widths, touch = staggered_overlap(rows, *stagger)
    elif zero is not None:
        centers, widths, touch = zero_band(rows, zero)
    else:
        centers, widths, touch = intervals(rows)
    req = {i: s * (1 if rows[i][0] == 0 else -1) for i, s in touch.items()}
    slopes = slope_coordinates(len(rows), req)
    for i, wanted in req.items():
        assert wanted * (slopes[(i+1) % len(rows)] - slopes[i]) > 0
    return centers, widths, touch, slopes


def parameters(rows, defect):
    n = len(rows)
    half = n//2
    layer_cycles = [[(p+2*j) % n for j in range(half)] for p in (0, 1)]
    target_cycles = [[(i+1)%n for i in layers] for layers in layer_cycles]
    centers, widths, slopes, offsets = ({} for _ in range(4))
    touches = []
    stagger = None
    if defect is not None and rows[defect] == (0, 0):
        prev, succ = (defect-1)%n, (defect+1)%n
        reader = prev if NONMIXED in rows[prev] else succ
        direction = (1 if rows[reader][0] == 0 else -1)*(1 if reader == prev else -1)
        stagger = direction
    for layers, targets in zip(layer_cycles, target_cycles, strict=True):
        zero = layers.index(defect) if defect in layers else None
        step = (targets.index(defect), stagger) if stagger is not None and defect in targets else None
        h, w, touching, a = per_cycle([rows[i] for i in targets], zero, step)
        centers.update(zip(layers, h, strict=True))
        widths.update(zip(layers, w, strict=True))
        slopes.update(zip(layers, a, strict=True))
        touches.append(touching)
    for layers, targets, touching in zip(layer_cycles, target_cycles, touches, strict=True):
        req = []
        for i, eta in touching.items():
            j = (i+1) % half
            u = 2*i + int(eta > 0)
            v = 2*j + int(eta < 0)
            req.append((u, v, -(slopes[layers[j]]-slopes[layers[i]])*centers[targets[i]]))
        if defect in layers:
            j = layers.index(defect)
            req.append((2*j, 2*j+1, F(0)))
        f = offset_coordinates(half, req)
        offsets.update(zip(layers, f, strict=True))
    return centers, widths, slopes, offsets


def graph(profile):
    n = len(profile)
    rows = {}
    for i, layer in enumerate(profile):
        for r, mode in enumerate(layer):
            l, h = (i-1) % n, (i+1) % n
            if mode == NONMIXED:
                rows[i, r] = (((l, 0), (l, 1)), ((h, 0), (h, 1)))
            else:
                rows[i, r] = (((l, 0), (h, mode)), ((l, 1), (h, 1^mode)))
    return rows


def safe_box(carrier, lines):
    """Give a uniform radius for every denominator and cross-block inequality."""
    cross = G["cross"]
    magnitude = 1 + max(abs(c) for line in lines.values() for c in line)
    margin = F(1)
    for (i, r), (left, right) in carrier.items():
        v = (i, r)
        homogeneous = {w: cross(lines[v], lines[w]) for w in (*left, *right)}
        for point in homogeneous.values():
            assert point[2]
            margin = min(margin, abs(point[2]))
        axis = i % 2
        for u, w in product(left, right):
            p, q = homogeneous[u], homogeneous[w]
            gap = p[axis]*q[2]-q[axis]*p[2]
            assert gap
            margin = min(margin, abs(gap))
    return margin/(64*magnitude**3)


def layout(profile):
    flips, rows, defect, reversed_at = normalize(profile)
    h, w, a, f = parameters(rows, defect)
    if defect is not None:
        neighbors = ((defect-1) % len(rows), (defect+1) % len(rows))
        left, right = sorted(neighbors, key=h.__getitem__)
        levels = {j: tuple(h[j]+(2*r-1)*w[j] for r in (0, 1)) for j in neighbors}
        active = {j: [z for r, z in enumerate(levels[j]) if rows[defect] == (2, 2)
                      or rows[j][r] == 0] for j in neighbors}
        low, high = max(active[left]), min(active[right])
        assert low < high
        threshold = next(low+(high-low)/2**e for e in range(1, 6)
                         if all(low+(high-low)/2**e not in v for v in levels.values()))
        turn = 1 if reversed_at == left else -1

    def candidate(epsilon):
        result = {}
        for i, row in enumerate(profile):
            for r in range(len(row)):
                k = r ^ flips[i]
                shift = h[i]+(2*k-1)*w[i]+epsilon*f[i][k]
                slope = epsilon*a[i]
                if i == defect:
                    adjustment = (2*k-1)*turn*epsilon**2
                    slope += adjustment
                    shift -= adjustment*threshold
                result[i, r] = (-slope, F(1), -shift) if i % 2 == 0 else (F(1), -slope, -shift)
        return result

    carrier = graph(profile)
    for exponent in count(4):
        e = F(1, 2**exponent)
        limit = candidate(e)
        if G["orders_valid"](carrier, limit):
            break
    lines = {}
    box = safe_box(carrier, limit)
    for v, eq in limit.items():
        scale = eq[int(not eq[0])]
        new = G["regular_near"](eq, lines, lambda new: max(
            abs(x*scale-y) for x, y in zip(new, eq, strict=True)) < box)
        lines[v] = tuple(x*scale for x in new)
    assert G["generic"](lines) and G["orders_valid"](carrier, lines)
    record = G["literal"](carrier, lines)
    return record | {"epsilon": str(e), "flips": flips, "profile": profile, "nonparallel_layer": defect,
                     "twisted_target": reversed_at,
                     "line_equations": [[str(c) for c in row] for row in lines.values()]}


def twist(profile, flips):
    n = len(profile)
    return tuple(tuple(NONMIXED if (old := row[r^flips[i]]) == NONMIXED else (
        old^flips[(i-1)%n]^flips[(i+1)%n]) for r in (0, 1)) for i, row in enumerate(profile))


def tests():
    by_size = []
    for n in (4, 5, 6, 7):
        for rows in product(LAYERS, repeat=n):
            _, _, touching, _ = per_cycle(rows)
            req = [(2*i+int(eta>0), 2*((i+1)%n)+int(eta<0), F(i))
                   for i, eta in touching.items()]
            offset_coordinates(n, req)
        by_size.append([n, len(LAYERS)**n])
    zero_width = []
    staggered = []
    for n in (5, 6, 7):
        count = 0
        for rows in product(LAYERS[1:], repeat=n):
            for zero in range(n):
                _, _, touching, _ = per_cycle(rows, zero)
                req = [(2*i+int(eta>0), 2*((i+1)%n)+int(eta<0), F(i))
                       for i, eta in touching.items()]
                offset_coordinates(n, [*req, (2*zero, 2*zero+1, F(0))])
                count += 1
        zero_width.append([n, count])
        count = 0
        for rows in product(LAYERS[1:], repeat=n):
            for edge, row in enumerate(rows):
                if row != (0, 0):
                    continue
                for direction in (-1, 1):
                    h, w, _, _ = per_cycle(rows, stagger=(edge, direction))
                    j = (edge+1)%n
                    assert h[j]-h[edge] == F(direction, 2)
                    assert w[j] == w[edge] == 1
                    count += 1
        staggered.append([n, count])

    rng = random.Random(7259)
    fixtures = {
        "all-halves-mixed": ((0, 2), (2, 0))*5,
        "one-overlap-in-each-direction": ((0, 0),)*2 + ((0, 2), (2, 0))*3,
        "only-one-disjoint-transition": ((2, 2), (0, 0)) + ((0, 0),)*6,
        "all-disjoint": ((2, 2),)*10,
        "longer-mixed": tuple(rng.choice(LAYERS) for _ in range(22)),
        "longer-all-touching": tuple((0, 2) if rng.randrange(2) else (2, 0) for _ in range(32)),
        "one-twist-all-touching": ((2, 2), (1, 2)) + ((2, 0), (0, 2))*4,
        "one-twist-some-overlap": ((2, 2), (2, 1), (0, 2), (0, 0)) + ((2, 0), (0, 2))*3,
        "one-twist-staggered": ((0, 0), (1, 2), (0, 2), (2, 0)) + ((0, 2), (2, 0))*3,
        "one-twist-staggered-single-overlap": ((0, 0), (2, 1), (2, 0), (0, 2)) + ((2, 0), (0, 2))*3,
    }
    fixtures["label-swaps"] = twist(fixtures["longer-mixed"], [rng.randrange(2) for _ in range(22)])
    results = {name: layout(rows) for name, rows in fixtures.items()}
    incoherent = ((1, 2),) + ((0, 2),)*7
    try:
        normalize(incoherent)
    except ValueError:
        pass
    else:
        raise AssertionError("opposite parity sums unexpectedly normalized")
    return {"per_cycle_checks": by_size, "zero_width_checks": zero_width, "staggered_checks": staggered,
            "layouts": results,
            "one_incompatible_parallel_pair_profile": incoherent,
            "literal_pairs": sum(v["literal_pairs"] for v in results.values())}


if __name__ == "__main__":
    print(json.dumps(tests(), indent=2, sort_keys=True))
