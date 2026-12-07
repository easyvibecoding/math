"""Lift the cycle controls to literal marked-point/segment incidences."""

from fractions import Fraction as F

from probe import at, det, intersection, param, sub


def incidence_counts(lines, n, deleted, private_split):
    support = {(i, d): n if private_split and i == 0 and d == 2 else i
               for i in range(n) for d in (1, 2)}
    points = {}
    blocks = {key: [] for key in support}
    for i in range(n):
        for d in (1, 2):
            j = (i + d) % n
            if deleted == frozenset({i, j}):
                continue
            name = ("contact", *sorted((i, j)))
            try:
                points[name] = intersection(lines[support[i, d]], lines[support[j, d]])
            except ZeroDivisionError:
                return None
            blocks[i, d].append(name)
            blocks[j, d].append(name)

    for i in range(n):
        q, direction = lines[i]
        if private_split and i == 0:
            p = lines[n][0]
            assert det(sub(p, q), direction) == 0
            names = [("private", i, 0)]
            points[names[0]] = p
        else:
            positions = [param(lines[i], points[name]) * (1 if d == 1 else -1)
                         for d in (1, 2) for name in blocks[i, d]]
            if min(positions) <= 0:
                return None
            gap = min(positions) / 2
            while True:
                placed = [at(q, direction, -gap), at(q, direction, gap)]
                if all(det(sub(p, other_q), other_d) != 0
                       for p in placed for j, (other_q, other_d) in enumerate(lines)
                       if i != j):
                    break
                gap /= 2
            names = [("private", i, k) for k in range(2)]
            points.update(zip(names, placed))
        blocks[i, 1].extend(names)
        blocks[i, 2].extend(names)

    if len(set(points.values())) != len(points):
        return None
    segments = set()
    for key, incident in blocks.items():
        line = lines[support[key]]
        marked = sorted((param(line, points[name]), points[name]) for name in incident)
        A, B = marked[0][1], marked[-1][1]
        segment = tuple(sorted((A, B)))
        if A == B or segment in segments:
            return None
        segments.add(segment)
        direction = sub(B, A)
        observed = {name for name, p in points.items()
                    if det(sub(p, A), direction) == 0 and all(
                        min(a, b) <= x <= max(a, b) for a, b, x in zip(A, B, p))}
        if observed != set(incident):
            return None
    return [len(points), len(segments)]


def lift_deletion(lines, deleted, private_split=False):
    n = len(lines)
    if not private_split:
        counts = incidence_counts(lines, n, deleted, False)
        assert counts == [4 * n - 1, 2 * n]
        return counts

    # The two formerly collinear hyperedges still share one marked point.
    q, d = lines[0]
    old_crossings = {intersection(lines[0], row) for row in lines[1:]}
    k = 1
    while at(q, d, k) in old_crossings:
        k += 1
    p = at(q, d, k)
    x, y = d
    eps = F(1, 16)
    for _ in range(200):
        other = (p, (x - eps * y, y + eps * x))
        if any(det(other[1], direction) == 0 and det(sub(p, anchor), direction) == 0
               for anchor, direction in lines):
            eps /= 2
            continue
        counts = incidence_counts([*lines, other], n, None, True)
        if counts is not None:
            assert counts == [4 * n - 1, 2 * n]
            return counts
        eps /= 2
    raise AssertionError("private mark deletion replay did not find an exact tilt")
