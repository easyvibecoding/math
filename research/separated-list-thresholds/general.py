"""Generate and check the sharp lists of Theorem 2 using exact arithmetic."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run Python without -O. The checks use assertions.")


def high_lists(m, Q, j):
    """Colour (i, c) is initially private to position i (numbered from 0)."""
    assert m >= 3 and m - 1 <= j <= min(Q, m)
    left = [[(i, c) for c in range(Q)] for i in range(m)]
    if j == m:
        return left, list(map(frozenset, product(*left)))
    h = Q // 2
    left[1][:h] = left[0][:h]
    shared = product(left[0][:h], *left[2:])
    private = product(left[0][h:], left[1][h:], *left[2:-1])
    return left, list(map(frozenset, shared)) + list(map(frozenset, private))


def verify_lists(left, right, Q, j, expected):
    """Check (1), then test every left choice for a blocking right list."""
    assert len(set(right)) == len(right) == expected
    assert all(j <= len(set(L)) == len(L) <= Q for L in left + right)
    for L in left:
        for R in right:
            if not R.isdisjoint(L):
                assert len(R.intersection(L)) == 1 and len(L) + len(R) >= Q + j
    # All the constructions have a common right list size. A right list
    # blocks exactly when it occurs among subsets of the chosen colours.
    k = len(right[0])
    assert all(len(R) == k for R in right)
    rows = set(right)
    for word in product(*left):
        assert any(frozenset(A) in rows for A in combinations(set(word), k))


def main():
    print("Theorem 2 | m Q thresholds for admissible j in [m-1,m]")
    for m in range(3, 7):
        for Q in range(m - 1, 7):
            counts = []
            for j in range(m - 1, min(m, Q) + 1):
                expected = Q**m if j == m else Q**(m-3) * ((3*Q**2 + 3)//4)
                left, right = high_lists(m, Q, j)
                assert all(len(L) == Q for L in left)
                assert all(len(R) == j for R in right)
                verify_lists(left, right, Q, j, expected)
                counts.append(expected)
            print(m, Q, counts)


if __name__ == "__main__":
    main()
