from itertools import combinations, product

# From the 12-page PDF, page 11. Label 7 will mean the line at infinity.
blocks = (
    ((1, 6), (4, 5)),
    ((0, 6), (4, 5)),
    ((3, 6), (4, 5)),
    ((2, 6), (4, 5)),
    ((0, 2), (1, 3)),
    ((0, 3), (1, 2)),
    ((0, 2), (1, 3)),
)
adj = [set(a + b) for a, b in blocks]
marked = {(i, j) for i in range(7) for j in adj[i] if i < j}
assert len(marked) == 14
assert all(len(ns) == 4 and i not in ns for i, ns in enumerate(adj))
assert all(i in adj[j] for i, ns in enumerate(adj) for j in ns)
cuts = [sum((i in S) != (j in S) for i, j in marked)
        for k in (2, 3) for S in map(set, combinations(range(7), k))]
assert len(cuts) == 56 and min(cuts) == 6

vertices = {(i, z): [] for i in range(7) for z in range(2)}
for i, j in sorted(marked):
    a = (i, int(j in blocks[i][1]))
    b = (j, int(i in blocks[j][1]))
    vertices[a].append(b)
    vertices[b].append(a)
unseen = set(vertices)
cycles = []
while unseen:
    start = min(unseen)
    word = [start]
    previous, next_one = start, vertices[start][0]
    while next_one != start:
        word.append(next_one)
        previous, next_one = next_one, next(z for z in vertices[next_one] if z != previous)
    unseen.difference_update(word)
    cycles.append(word)
assert sorted(map(len, cycles)) == [6, 8]
print("essential cuts:", len(cuts), "minimum:", min(cuts))
print("occurrence cycles:", cycles)

symbols = list(combinations(range(8), 3)) + [(i,) for i in range(7)]
bits = {symbol: 1 << i for i, symbol in enumerate(symbols)}
def chi(*labels):
    return bits[tuple(sorted(labels))]

basis = {}
equations = []

def reduce(mask):
    value = 0
    used = set()
    for pivot, (row, rhs, proof) in sorted(basis.items(), reverse=True):
        if (mask >> pivot) & 1:
            mask ^= row
            value ^= rhs
            used ^= proof
    return mask, value, used

def add(label, mask, value):
    residue, implied, support = reduce(mask)
    assert residue or value == implied
    if residue:
        support.add(label)
        basis[residue.bit_length() - 1] = residue, value ^ implied, support
    equations.append((label, mask, value))

for i, (lower, upper) in enumerate(blocks):
    for a, b in product(lower, upper):
        add(f"C{i}{a}{b}", chi(i, a, b) ^ chi(7, i, a) ^ chi(7, i, b) ^ bits[(i,)], int(a > b))

# GP identity is [iab][icd]-[iac][ibd]+[iad][ibc]=0.
# The three product signs have the same ordered-to-canonical adjustment.
# Each GP pair prevents both affine forms from being 0.
gp = []
for i in range(8):
    for a, b, c, d in combinations((j for j in range(8) if j != i), 4):
        first = chi(i, a, b) ^ chi(i, c, d)
        second = chi(i, a, c) ^ chi(i, b, d)
        third = chi(i, a, d) ^ chi(i, b, c)
        gp.append(((i, a, b, c, d), (
            (first ^ second, 1), (first ^ third, 0), (second ^ third, 1))))

def units_and_contradictions():
    options = []
    defeats = []
    for key, forms in gp:
        status = [reduce(mask) for mask, _ in forms]
        zeros = [j for j, (r, t, proof) in enumerate(status) if not r and t == forms[j][1]]
        if len(zeros) == 3:
            defeats.append((key, [sorted(x[2]) for x in status]))
        if len(zeros) == 1:
            z = zeros[0]
            free = (z + 1) % 3
            if status[free][0]:
                options.append((key, z, free, sorted(status[z][2]), forms[free]))
    return options, defeats

target = (6, 0, 1, 2, 5)
def seek(plan, remaining):
    options, defeats = units_and_contradictions()
    for key, detail in defeats:
        if key == target and remaining == 0:
            return plan, detail
    if remaining == 0:
        return None
    saved = dict(basis)
    for key, z, free, reason, (mask, offset) in options:
        name = f"U{len(plan)+1}"
        add(name, mask, 1 ^ offset)
        result = seek(plan + [(name, key, z, free, reason)], remaining - 1)
        basis.clear()
        basis.update(saved)
        equations.pop()
        if result is not None:
            return result
    return None

result = seek([], 3)
assert result is not None
plan, detail = result
for unit in plan:
    print("force", *unit)
print("contradiction", target, detail)
print("comparison equations:", 28, "units:", len(plan), "GP clauses considered:", len(gp))
