"""Independently compare small recognition decisions with the determinant sign classifier."""
import runpy, itertools, sys, random
from pathlib import Path
STUDY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(STUDY))
import recognize as R
C = runpy.run_path(str(R.ROOT / 'projective-chart/parity-replay.py'))['classify']
rng = random.Random(1567)
for n in (5, 6):
    for missing in (False, True):
        edges = [e for e in itertools.combinations(range(n), 2) if n == 5 or e[0] // 2 != e[1] // 2]
        if missing:
            edges.pop(0)
        options = []
        for v in range(n):
            ns = [a + b - v for a, b in edges if v in (a, b)]
            options.append([[[ns[k]] + ns[3:], sorted(set(ns[:3]) - {ns[k]})] for k in range(3)])
        counts = [0, 0]
        for p in itertools.product(*options):
            ref = C(p)['status'] == 'realizable'
            labels = list(range(n))
            rng.shuffle(labels)
            z = [None] * n
            for i, r in enumerate(p):
                z[labels[i]] = [[labels[j] for j in b] for b in r]
            ans = R.decide(R.read_carrier(z))
            assert ans[0] == ref, (p, z, ans, ref)
            counts[ref] += 1
        print(n, missing, counts, flush=True)
