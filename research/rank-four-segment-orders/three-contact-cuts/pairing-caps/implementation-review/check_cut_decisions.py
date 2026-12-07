"""Independently check cut decisions and labeled copies of the seven-support obstruction."""
import sys, runpy, itertools, random, os, collections
from pathlib import Path
STUDY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(STUDY))
import recognize as R
C = runpy.run_path(str(R.ROOT / 'projective-chart/parity-replay.py'))['classify']
p = [[[i ^ 1, 6], [4, 5]] for i in range(4)] + [[[0, 2], [1, 3]], [[0, 3], [1, 2]], [[0, 2], [1, 3]]]
print(C(p)['status'], flush=True)
for perm in itertools.permutations(range(7)):
    u = R.labeled(p, perm)
    assert R.high_cut(u, R.edges_of(u)) == (False, 'seven_support_obstruction')
print('7 relabels 5040')
rng = random.Random(2311)
cnt = collections.Counter()
for k in range(1, 5):
    for j in range(16):
        a = []
        for i in range(8):
            ns = list(set(range(i // 4 * 4, i // 4 * 4 + 4)) - {i})
            if i % 4 < k:
                ns.append(i ^ 4)
            rng.shuffle(ns)
            a.append([ns[:2], ns[2:]])
        t = R.read_carrier(a)
        assert R.essential_cut(8, R.edges_of(t))[0] == k
        ok, why = R.decide(t)
        assert ok
        cnt[why] += 1
print(cnt)
p = [[[2], [3, 4]], [[2], [3, 4]], [[0, 1], [3, 4]], [[0, 1], [2, 4]], [[0, 2], [1, 3]]]
assert C(p)['status'] != 'realizable'
for k in [1, 2]:
    t = [[b[:] for b in row] for row in p]
    for i in range(4):
        ns = sorted(set(range(5, 9)) - {i + 5})
        if i < k:
            ns.append(i)
            t[i][0].append(5 + i)
        t.append([ns[:2], ns[2:]])
    for j in range(30):
        perm = rng.sample(range(9), 9)
        assert not R.decide(R.labeled(t, perm))[0]
print('60 embedded negative')
