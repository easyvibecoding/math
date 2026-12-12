"""Check the original forbidden pairs directly. Run from this directory."""
from collections import Counter
from itertools import product
from pathlib import Path

words = list(product(range(3), repeat=4))


def blocked(a, b, x):
    return len({b[i] for i in range(4) if a[i] == x[i]}) == 3


rows = [tuple(tuple(map(int, col)) for col in line.split())
        for line in Path("witness.txt").read_text().splitlines()]
assert len(rows) == 17
assert all(a in words and b in words for a, b in rows)
sizes = Counter(sum(blocked(a, b, x) for x in words)
                for a in words for b in words)
assert sizes == {0: 3645, 5: 2916}
print("blocked count -> number of possible rows", sorted(sizes.items()))
hits = [[j for j, (a, b) in enumerate(rows, 1) if blocked(a, b, x)]
        for x in words]
assert all(hits)
print("multiplicity -> number of words", sorted(Counter(map(len, hits)).items()))
print("uncovered after deleting row j, j=1..17",
      [hits.count([j]) for j in range(1, 18)])
print("first blocking row, prefixes 00..22 down, suffixes 00..22 across")
for i in range(0, 81, 9):
    print(" ".join(f"{h[0]:2}" for h in hits[i:i+9]))

# Compare all three presentations of the certificate to the search result.
encoded = Path("search-output.txt").read_text().splitlines()[-1].split()
assert encoded[0] == "0:"
for (a, b), code in zip(rows, sorted(map(int, encoded[1:])), strict=True):
    center, directions = divmod(code, 6)
    assert a == tuple(center // (3 ** i) % 3 for i in range(4))
    assert tuple(i for i in range(4) if b[i] == 0) == (
        (0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)
    )[directions]

tex = Path("paper.tex").read_text()
lean = Path("K4nConflict.lean").read_text()
vectors = []
lines = tex.splitlines()
start = next(i for i, line in enumerate(lines) if line.startswith("1 & "))
for j, (a, b) in enumerate(rows, 1):
    first, second = ("".join(map(str, word)) for word in (a, b))
    assert f"{j} & {first} & {second} " in lines[start + j - 1]
    vectors.append(f"(![{','.join(first)}], ![{','.join(second)}])")
assert (",\n  ".join(vectors)) in lean
for i in range(9):
    prefix = str(i // 3) + str(i % 3)
    assert prefix + " & " + " & ".join(str(h[0]) for h in hits[i*9:i*9+9]) in tex
