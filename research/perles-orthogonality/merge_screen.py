"""Exact polarity check of full-rank matchings on Perles points and lines."""
from collections import Counter
from itertools import combinations, product
import json
from verify import Q5, cross, dot, perles_points, lines_of, matches_to_graph, number


def inverse(M):
    adjugate_columns = tuple(cross(M[i-2], M[i-1]) for i in range(3))
    denom = Q5.lift(dot(M[0], adjugate_columns[0]))
    return tuple(tuple(Q5.lift(x)/denom for x in row) for row in zip(*adjugate_columns, strict=True))


def multiply(M, N):
    return tuple(tuple(dot(r, c) for c in zip(*N, strict=True)) for r in M)


def apply(M, v):
    return tuple(dot(row, v) for row in M)


def gram_match(points, normals, matches):
    for selected in combinations(matches, 3):
        P = tuple(points[p] for p, _ in selected)
        if dot(P[0], cross(P[1], P[2])):
            break
    else:
        return "rank-under-3", None

    normalized = {
        p: tuple(Q5.lift(x)/dot(normals[l], points[p]) for x in normals[l])
        for p, l in matches
    }
    value = {(p, q): dot(normalized[p], points[q]) for p in normalized for q in normalized}
    weights = {}
    components = []
    for p in normalized:
        if p in weights:
            continue
        weights[p] = Q5(1)
        queue = [p]
        for a in queue:
            for b in normalized:
                if a == b or not value[a, b]:
                    continue
                w = weights[a]*value[a, b]/value[b, a]
                if b not in weights:
                    weights[b] = w
                    queue.append(b)
                elif weights[b] != w:
                    return "inconsistent", None
        components.append(queue)

    R = tuple(tuple(weights[p]*x for x in normalized[p]) for p, _ in selected)
    S = multiply(inverse(P), R)
    if any(S[i][j] != S[j][i] for i, j in combinations(range(3), 2)):
        return "asymmetric", None
    for p in normalized:
        if any(cross(apply(S, points[p]), normalized[p])):
            return "incompatible-linear-relation", None
    if min(S[0][0].sign(),
           (S[0][0]*S[1][1]-S[0][1]*S[1][0]).sign(),
           dot(S[0], cross(S[1], S[2])).sign()) != 1:
        return "not-positive-definite", None

    names, edges = matches_to_graph(matches)
    for scales in product((1, 2, 3), repeat=len(components)):
        if len(components) > 1:
            w = {p: scales[j]*weights[p] for j, component in enumerate(components) for p in component}
            S = multiply(inverse(P), tuple(tuple(w[p]*x for x in normalized[p]) for p, _ in selected))
        T = inverse(S)
        Sc = {p: apply(S, v) for p, v in points.items()}
        Tc = {l: apply(T, v) for l, v in normals.items() if l in names}
        collision = any(any(Sc[p]) and not any(cross(Sc[p], normals[l]))
                        for p in points for l in Tc)
        if collision:
            continue
        actual = set()
        for a, b in combinations(names, 2):
            dot_value = (dot(Sc[a], points[b]) if a in points and b in points
                         else dot(points[a], normals[b]) if a in points
                         else dot(Tc[a], normals[b]))
            if not dot_value:
                actual.add(tuple(sorted((a, b))))
        assert edges <= actual
        return ("faithful" if actual == edges else "extra-orthogonalities",
                {"matches": matches, "form": [[number(x) for x in row] for row in S],
                 "extra_orthogonalities": sorted(actual - edges), "edges": sorted(edges)})
    return "additional-collision", None


def compatible_matches(points, normals):
    allowed = tuple((p, n) for p in points for n in normals if dot(points[p], normals[n]))
    compat = {pair: [] for pair in allowed}
    for (p, n), (q, m) in combinations(allowed, 2):
        if p == q or n == m:
            continue
        a = dot(points[p], normals[m])*dot(points[q], normals[m])
        b = dot(points[q], normals[n])*dot(points[p], normals[n])
        if Q5.lift(a).sign() == Q5.lift(b).sign():
            compat[p, n].append((q, m))
    compat = {pair: set(others) for pair, others in compat.items()}

    def descend(prefix, options):
        if len(prefix) >= 4:
            yield prefix
        for item in options:
            yield from descend(prefix + (item,), [k for k in options if k in compat[item]])
    return descend((), allowed)


def run_screen(points):
    normals = lines_of(points)
    outcomes = Counter()
    examples = {}
    for pairs in compatible_matches(points, normals):
        result, cert = gram_match(points, normals, pairs)
        outcomes[len(pairs), result] += 1
        if cert is not None:
            examples.setdefault((len(pairs), result), cert)
    return {"screen": [[k, result, counts] for (k, result), counts in sorted(outcomes.items())],
            "examples": list(examples.values())}


if __name__ == '__main__':
    points = perles_points()
    conjugate = {p: tuple(Q5(x.a, -x.b) if isinstance(x, Q5) else x for x in v)
                 for p, v in points.items()}
    print(json.dumps({"positive_root": run_screen(points), "negative_root": run_screen(conjugate)}, indent=2))
