"""Check explicit obstructions in the smaller palettes used in the note."""

from itertools import combinations, product


def check(sizes, conflicts):
    pairs = list(combinations(range(len(sizes)), 2))
    assert len(pairs) == len(conflicts)
    for (i, j), (a, b) in zip(pairs, conflicts):
        assert 0 <= a < sizes[i] and 0 <= b < sizes[j]
    choices = list(product(*(range(size) for size in sizes)))
    for choice in choices:
        assert any((choice[i], choice[j]) == bad for (i, j), bad in zip(pairs, conflicts))
    return len(choices)


if __name__ == "__main__":
    k4 = [(0, 0), (0, 0), (1, 0), (1, 1), (0, 1), (0, 1)]
    k6 = [(0, 0), (1, 0), (1, 0), (0, 0), (1, 0), (1, 2), (1, 2), (1, 1),
          (0, 1), (1, 1), (0, 2), (2, 2), (0, 2), (2, 2), (2, 2)]
    print(f"K4, all binary lists: all {check((2, 2, 2, 2), k4)} choices conflict.")
    print(f"K6, two binary lists: all {check((2, 2, 3, 3, 3, 3), k6)} choices conflict.")
