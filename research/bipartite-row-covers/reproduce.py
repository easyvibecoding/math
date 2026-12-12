"""Deterministic finite checks of Sections 2, 4 and 5 (standard library only)."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run without Python optimization so that all checks execute.")


def audit_rows(q, left, rows):
    """Count blocking rows per word by testing every possible right colour."""
    assert all(len(set(block)) == len(block) == q for block in left)
    for right, edges in rows:
        assert len(set(right)) == len(right) == q and len(edges) == len(left)
    coverage = Counter()
    for word in product(*left):
        hits = 0
        for right, edges in rows:
            if all(any(x == edge == y for x, edge in zip(word, edges))
                   for y in right):
                hits += 1
        coverage[hits] += 1
    assert coverage[0] == 0 and sum(coverage.values()) == q**len(left)
    return sorted(coverage.items())


def nineteen():
    left = ("abc", "ade", "bfg", "hij")
    first = [(x+y+z, ("a" if x == "a" else "b")+x+y+z)
             for x, y, z in product(*left[1:]) if x == "a" or y == "b"]
    last = [("c"+x+y, "c"+x+y+"h") for x, y in product("de", "fg")]
    assert len(first) == 15 and len(last) == 4
    rows = first + last
    assert len(set(rows)) == 19
    # Compare the parameters of the Lean constructors with the printed table.
    lean = Path(__file__).with_name("RowCovers.lean").read_text(encoding="utf8")
    definition = lean.split("def rows : Fin 19 → Row := ![")[1].split("]")[0]
    names = [name.strip() for name in definition.split(",")]
    expected = []
    for right, _ in rows:
        tag, letters = ("last", right[1:]) if right[0] == "c" else ("first", right)
        expected.append(tag + " " + " ".join(str(ord(c)-97) for c in letters))
    assert [re.sub(r"\s+", " ", name) for name in names] == expected
    print("q=3 left=4 rows=15+4 words=81 block_multiplicities=",
          audit_rows(3, left, rows), sep="")


def stars(q, groups):
    """Groups give the marked counts in the blocks of Section 4."""
    assert sum(map(len, groups)) == q and all(sum(g) == q for g in groups)
    blocks = [tuple(range(i*q, i*q+q)) for i in range(q)]
    centres = []
    offset = 0
    for group in groups:
        centres.append(tuple(c for i, h in enumerate(group)
                             for c in blocks[offset+i][:h]))
        offset += len(group)
    rows = []
    for word in product(*blocks):
        hits = [next((c for c in word if c in centre), None) for centre in centres]
        if None not in hits:
            rows.append((word, word + tuple(hits)))
    assert len(rows) == prod(q**len(g) - prod(q-h for h in g) for g in groups)
    hist = audit_rows(q, blocks + centres, rows)
    print(f"q={q} groups={groups} rows={len(rows)} words={q**(q+len(groups))}"
          f" block_multiplicities={hist}")


def cross_box(box):
    """Return pairs of full coordinate lines through points of this box."""
    by_size = defaultdict(list)
    for i, side in enumerate(box):
        by_size[len(side)].append(i)
    pairs, leftover = [], []
    for directions in by_size.values():
        while len(directions) > 1:
            pairs.append((directions.pop(), directions.pop()))
        leftover.extend(directions)
    if len(leftover) == 2:
        pairs.append(tuple(leftover))
    for i, j in pairs:
        subbox = list(box)
        subbox[i], subbox[j] = (None,), (None,)
        for word in product(*subbox):
            for k in range(max(len(box[i]), len(box[j]))):
                centre = list(word)
                centre[i] = box[i][k % len(box[i])]
                centre[j] = box[j][k % len(box[j])]
                yield tuple(centre), i, j
    if len(leftover) == 1:
        i, = leftover
        subbox = list(box)
        subbox[i] = box[i][:1]
        for centre in product(*subbox):
            yield centre, i, (i+1) % len(box)


def crosses(q, s):
    """Test the prime-field examples using integer arithmetic modulo s."""
    assert s in (2, 3) and q >= s
    a = q // s
    classes = [tuple(range(i, q, s)) for i in range(s)]
    cosets = defaultdict(list)
    for z in product(range(s), repeat=s+1):
        w = sum(z[:-1]) % s, (z[-1]+sum(i*z[i] for i in range(s))) % s
        box = tuple(classes[c] for c in z)
        cosets[w].extend(cross_box(box))
    assert len(cosets) == s*s
    upper = Fraction(q**s, 2*s) * (s+1+Fraction(q, s*a))
    if s % 2 and q % s == 0:
        upper = Fraction(q**s*(s+1), 2*s)
    counts = []
    for rows in cosets.values():
        counts.append(len(rows))
        blocked = set()
        for centre, i, j in rows:
            assert i != j
            for direction in (i, j):
                for value in range(q):
                    blocked.add(centre[:direction]+(value,)+centre[direction+1:])
        assert blocked == set(product(range(q), repeat=s+1))
    assert Fraction(sum(counts), s*s) <= upper
    print(f"q={q} s={s} block_words={q**(s+1)} coset_counts={sorted(counts)}"
          f" average_bound={upper}")


if __name__ == "__main__":
    nineteen()
    stars(2, [[1, 1]])
    stars(3, [[1, 1, 1]])
    stars(3, [[2, 1], [3]])
    stars(4, [[2, 2], [2, 2]])
    for case in ((2, 2), (3, 2), (3, 3), (4, 3), (5, 3), (6, 3)):
        crosses(*case)
