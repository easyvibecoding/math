"""Independently construct integer segment arrangements and check their exact hypergraphs."""
from pathlib import Path
import random, sys, math, json, subprocess, itertools, collections
from fractions import Fraction as F
STUDY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(STUDY))
import recognize as r
rng = random.Random(760125)
from tempfile import TemporaryDirectory
scratch = TemporaryDirectory()
tmp = Path(scratch.name)
tot = collections.Counter()

def call(obj, name, carrier=False, ok=True):
    p = tmp / (name + '.json')
    p.write_text(json.dumps(obj))
    a = subprocess.run([sys.executable, '-B', str(STUDY / 'recognize.py'), str(p)] + (['--carrier'] if carrier else []), capture_output=True, text=True, timeout=25)
    if not ok:
        assert a.returncode == 2 and 'Traceback' not in a.stderr, (name, a)
        tot['invalid'] += 1
        return
    assert a.returncode == 0, (a.stdout, a.stderr)
    tot['cli'] += 1
    return json.loads(a.stdout)['realizable']

def check(z, expect, name=None):
    p, err = r.reduce_hypergraph(z)
    v, reason = (False, err) if err else r.decide(p)
    assert v == expect, (z, p, reason)
    tot[reason] += 1
    if name:
        assert call(z, name) == expect

def truegeom(pts, segs, name=None):
    assert len(set(pts)) == len(pts) and len({tuple(sorted(s)) for s in segs}) == len(segs)
    assert all((isinstance(u, int) for p in pts + [v for ab in segs for v in ab] for u in p))

    def on(p, s):
        (a, b), (c, d) = s
        x, y = p
        return (x - a) * (d - b) == (y - b) * (c - a) and (x - a) * (x - c) + (y - b) * (y - d) <= 0
    e = [[i for i, p in enumerate(pts) if on(p, s)] for s in segs]
    assert len(set(map(tuple, e))) == len(e) and max(map(len, e), default=0) <= 4
    assert max(collections.Counter(itertools.chain(*e)).values(), default=0) <= 2
    rng.shuffle(e)
    for b in e:
        rng.shuffle(b)
    check(dict(vertex_count=len(pts), edges=e), True, name)
    tot['real_integer'] += 1
for i in range(350):
    b = rng.randrange(3, 12)
    P = [(10 * j, 0) for j in range(2 * b + 2)]
    S = [((10 * j - 1, 0), (10 * j + 31, 0)) for j in range(0, 2 * b, 2)]
    for y, x1, x2, x3, x4 in [(10, 0, 30, 10, 40), (20, 0, 30, 10, 20), (30, 0, 30, 0, 20), (40, 0, 30, 10, 10)]:
        P.extend(((j, y) for j in range(0, 51, 10)))
        S.extend([((x1 - 1, y), (x2 + 1, y)), ((x3 - 2, y), (x4 + 2, y))])
    P.extend([(150, 50), (160, 50), (155, 45), (155, 55), (160, 60)])
    S += [((150, 50), (160, 50)), ((155, 45), (155, 55)), ((300, 6), (300, 17))]
    a, b, c, d = (rng.randint(3, 10), rng.randint(-2, 2), rng.randint(-2, 2), rng.randint(3, 10))
    f = lambda p: (a * p[0] + b * p[1], c * p[0] + d * p[1])
    truegeom([f(p) for p in P], [(f(v), f(w)) for v, w in S], 'collinear' if i == 0 else None)
for n in range(5, 11):
    for z in range(18):
        E = {tuple(sorted((i, (i + d) % n))) for i in range(n) for d in [1, 2]}
        if z % 3 == 1:
            E.pop()
        if z % 3 == 2 and n >= 8:
            E = {tuple(sorted((i, (i + d) % n))) for i in range(n) for d in [1, 3]}
        while True:
            L = list(zip(rng.sample(range(-100, 100), n), rng.sample(range(-200, 200), n)))
            if all(((b[0] - a[0]) * (c[1] - a[1]) != (c[0] - a[0]) * (b[1] - a[1]) for a, b, c in itertools.combinations(L, 3))):
                break

        def xx(i, j):
            return F(L[j][1] - L[i][1], L[i][0] - L[j][0])

        def pt(i, x):
            return (x, L[i][0] * x + L[i][1])
        P = [pt(i, xx(i, j)) for i, j in E]
        S = []
        for i in range(n):
            js = [u + v - i for u, v in E if i in (u, v)]
            w = sorted((xx(i, j) for j in js))
            for a in itertools.count(3):
                m = w[1] + (w[2] - w[1]) / a
                k = w[2] - (w[2] - w[1]) / a
                if all((xx(i, j) not in (m, k) for j in range(n) if j != i)):
                    break
            P.extend([pt(i, m), pt(i, k)])
            S.extend([(pt(i, w[0]), pt(i, k)), (pt(i, m), pt(i, w[-1]))])
        D = math.lcm(*(x.denominator for p in P for x in p))
        f = lambda p: tuple((int(x * D) for x in p))
        truegeom([f(p) for p in P], [(f(x), f(y)) for x, y in S], f'geom{n}' if z == 0 else None)
for tag, E in [('ring', [[0, 1, 4, 5], [0, 1, 2, 3], [2, 3, 4, 5]]), ('extra', [[0, 1, 4], [0, 1, 2, 3], [2, 3, 4]]), ('double', [[0, 1, 4], [0, 1, 5], [2, 3, 4], [2, 3, 5]])]:
    for k in range(50):
        perm = rng.sample(range(6), 6)
        rng.shuffle(E)
        check(dict(vertex_count=6, edges=[[perm[x] for x in b] for b in E]), False, tag if k == 0 else None)

def pack(rows):
    seen = {}
    E = []
    for i, parts in enumerate(rows):
        cut = [len(seen), len(seen) + 1]
        seen[i, 'a'] = 0
        seen[i, 'b'] = 0
        for block in parts:
            E.append(cut + [seen.setdefault(tuple(sorted([i, j])), len(seen)) for j in block])
    return dict(vertex_count=len(seen), edges=E)
for n in range(7, 15):
    for z in range(4):
        J = rng.sample(range(n), n)
        g = [None] * n
        for i, v in enumerate(J):
            a, b, c, d = [J[(i + h) % n] for h in (-2, -1, 1, 2)]
            g[v] = [[b, c], [a, d]] if i <= z else [[a, c], [b, d]]
        check(pack(g), bool(z % 2), f'sq{n}' if z == 0 and n < 10 else None)
for m in range(6, 14):
    J = rng.sample(range(m + 1), m + 1)
    w = J[m]
    g = [None] * (m + 1)
    for i, v in enumerate(J[:m]):
        near = [J[(i + h) % m] for h in (-1, 1)]
        far = [w if {i, (i + h) % m} in [{m - 1, 1}, {0, 2}] else J[(i + h) % m] for h in (-2, 2)]
        g[v] = [near, far]
    g[w] = [[J[m - 1], J[1]], [J[0], J[2]]] if m % 2 else [[J[0], J[1]], [J[m - 1], J[2]]]
    check(pack(g), False, f'repeat{m}' if m <= 8 else None)
for t in [[], {}, dict(vertex_count=True, edges=[]), dict(vertex_count=4, edges=[[0, 0]]), dict(vertex_count=4, edges=[[1, 2], [2, 1]]), dict(vertex_count=4, edges=[[1], [1, 2], [1, 3]]), dict(vertex_count=3, edges=[[3]]), dict(vertex_count=6, edges=[[0, 1, 2, 3, 4]])]:
    call(t, 'bad', ok=False)
for t in [None, [[[1]], []], [[[0]]], [[[1], [1]], [[0]]]]:
    call(t, 'bad', carrier=True, ok=False)
print(json.dumps(dict(tot), sort_keys=True))
