"""Check the weights, the four-position obstructions and root padding."""
from collections import Counter
from itertools import combinations, product

from general import high_lists, verify_lists

if not __debug__:
    raise RuntimeError("Run Python without -O. The checks use assertions.")


def check(Q, groups, entries):
    """Entries are twice the weights, so half-integral cases stay exact.

    Each class is encoded by (size, support mask). The four bits indicate
    left positions. This checker infers pair constraints from the masks.
    """
    for bit in (1, 2, 4, 8):
        assert sum(size for size, mask in groups.values() if mask & bit) == Q
    loads = Counter()
    for family, weight in entries.items():
        assert weight >= 0
        if not weight:
            continue
        covered = 0
        for i in family:
            size, mask = groups[i]
            assert size > 0
            covered |= mask
        assert covered == 15
        for i, j in combinations(sorted(family), 2):
            u, U = groups[i]
            v, V = groups[j]
            if not U & V:
                loads[i, j] += weight
                assert loads[i, j] <= 2*u*v
    assert sum(entries.values()) >= Q*Q


def weights(Q):
    """Enumerate all nonnegative integer sizes in the two normal forms."""
    nc = nt = 0
    for a in range(Q+1):
        for b in range(min(a, Q-a)+1):
            for c in range(a+1):
                for d in range(b+1):
                    p, q, r, s = Q-a-b, Q-a-d, Q-c-d, Q-c-b
                    groups = dict(a=(a, 3), b=(b, 9), c=(c, 12), d=(d, 6),
                                  p=(p, 1), q=(q, 2), r=(r, 4), s=(s, 8))
                    w = min((a-b)*r, (a-d)*s, r*s)
                    E = dict(ac=a*c, bd=b*d, abr=b*r, ads=d*s, ars=w)
                    if 2*a < Q:
                        E.update(pqrs=min(p*q, p*s, r*s-w), bcq=min(b, c)*q)
                    check(Q, groups, {key: 2*v for key, v in E.items()})
                    nc += 1
            for c in range(b+1):
                for h in range(Q-a-b+1):
                    p, q, r = Q-h-b-c, Q-h-a-c, Q-h-a-b
                    groups = dict(a=(a, 6), b=(b, 5), c=(c, 3), h=(h, 7),
                                  p=(p, 1), q=(q, 2), r=(r, 4), D=(Q, 8))
                    E = dict(hD=2*Q*h)
                    if a >= b+c:
                        E.update(abD=2*Q*b, acD=2*Q*c)
                        if 2*(h+b+c) < Q:
                            E.update(apD=2*min(a*p, Q*(a-b-c)), pqrD=2*q*r)
                    else:
                        E.update(abD=Q*(a+b-c), acD=Q*(a+c-b),
                                 bcD=Q*(b+c-a), pqrD=2*q*r)
                    check(Q, groups, E)
                    nt += 1
    return nc, nt


def threshold(Q, j):
    assert Q >= j >= 1
    if j == 1:
        return 1 if Q <= 4 else Q
    if j == 2:
        return (Q*Q + 1)//2
    if j == 3:
        return Q*((3*Q*Q + 3)//4)
    if j == 4:
        return Q**4
    return float("inf")


def witness(Q, j):
    assert 1 <= j <= min(Q, 4)
    groups = [[(i, k) for k in range(Q)] for i in range(4)]
    if j == 1:
        if Q <= 4:
            return [[(i, 0)] for i in range(4)], [frozenset((i, 0) for i in range(Q))]
        return groups, [frozenset([v]) for v in groups[0]]
    if j == 2:
        edges = [g[:(Q+i%2)//2] for i, g in enumerate(groups)]
        return [edges[i-1] + edges[i] for i in range(4)], [
            frozenset(pair) for i in range(2) for pair in product(edges[i], edges[i+2])]
    return high_lists(4, Q, j)


def padding(t, j):
    """Exhaust the vectors of disjoint root lists in the lower bound."""
    Q = t+j
    roots = [frozenset((-1-i, c) for c in range(Q)) for i in range(t)]
    assert all(A.isdisjoint(B) for A, B in combinations(roots, 2))
    left, right = witness(Q, j)
    verify_lists(left, right, Q, j, threshold(Q, j))
    count = 0
    for vector in product(*roots):
        chosen = frozenset(vector)
        padded = [[frozenset(L) | chosen if len(L) < Q else frozenset(L)
                   for L in side] for side in (left, right)]
        for side, original in zip(padded, (left, right)):
            for L, base in zip(side, original):
                assert len(L) == Q and L - chosen == frozenset(base)
                assert all(len(L & R) <= 1 for R in roots)
        assert all(len(L & R) <= 1 for L in padded[0] for R in padded[1])
        count += 1
    assert count == Q**t
    return count


def main():
    print("Theorem 1 | Q cycle-tuples triangle-tuples checked finite thresholds (Q <= 10)")
    for Q in range(1, 21):
        counts = weights(Q) if Q >= 2 else (0, 0)
        checked = []
        if Q <= 10:
            for j in range(1, min(Q, 4)+1):
                left, right = witness(Q, j)
                verify_lists(left, right, Q, j, threshold(Q, j))
                checked.append(len(right))
        print(Q, *counts, checked)
    print("Theorem 4 | t vectors checked for j=1,2,3,4")
    for t in range(3):
        print(t, [padding(t, j) for j in range(1, 5)])
    print("Theorem 4 | t=4 j=2 vectors checked", padding(4, 2))


if __name__ == "__main__":
    main()
