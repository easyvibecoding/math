from fractions import Fraction as F
from itertools import combinations

# Check the useful-empty/full-table alternative on every 4 by 4 support mask
# with two pairs in each color, with no inactive row or column.
full = (1 << 16) - 1
rows = [15 << (4 * i) for i in range(4)]
cols = [4369 << j for j in range(4)]
row_pair = [rows[0] | rows[1], rows[2] | rows[3]]
col_pair = [cols[0] | cols[1], cols[2] | cols[3]]
count = 0
for table in range(full + 1):
    if any(not (table & group) for group in rows + cols):
        continue
    useful = any(
        not table & (1 << (4 * i + j))
        and table & rows[i] & ~col_pair[j // 2]
        and table & cols[j] & ~row_pair[i // 2]
        for i in range(4) for j in range(4)
    )
    assert useful == (table != full)
    count += 1
print("4 by 4 active masks checked", count)

# Useful-empty small example: 3 active links per color, a direct fourth
# link, and one shared support per cell of 3 by 3 except cell (0, 0).
# Link 0 and the direct link 3 are opposite. Links 1 and 2 are opposite.
red = ("u", "v")
blue = ("s", "t")
supports = [f"{i}{j}" for i in range(3) for j in range(3) if i or j]
V = list(red + blue) + supports
red_rows = {i: [v for v in supports if int(v[0]) == i] for i in range(3)}
blue_cols = {i: [v for v in supports if int(v[1]) == i] for i in range(3)}
labels = {}
colors = {}
port_edge = {}

def scalar(endpoints, chains, direction, increasing, ordinary, special):
    for j in range(4):
        starts, ends = endpoints
        if j == 1 and direction == -1:
            starts, ends = ends, starts
        chain = [starts] + (chains.get(j, [])[::direction] if j == 1 else chains.get(j, [])) + [ends]
        v_cut = chain.index(special) if j == 1 else None
        for k, (a, b) in enumerate(zip(chain, chain[1:])):
            key = tuple(sorted((a, b)))
            assert key not in labels
            labels[key] = F(ordinary[j] if j != 1 else increasing[int(k >= v_cut)])
            colors[key] = endpoints
            if a in endpoints:
                port_edge[a, j] = key
            if b in endpoints:
                port_edge[b, j] = key

scalar(red, red_rows, -1, (-3, -1), {0: 0, 2: -2, 3: -3}, "10")
scalar(blue, blue_cols, 1, (1, 3), {0: 0, 2: 2, 3: 3}, "01")
assert len(labels) == 24
adj = {v: [key for key in labels if v in key] for v in V}

def separated(left, right):
    return max(left) < min(right) or max(right) < min(left)

for v in V:
    assert len(adj[v]) == 4
    if v in red + blue:
        a = (0, 1) if v in (red[0], blue[0]) else (0, 2)
        L = [labels[port_edge[v, j]] for j in a]
        R = [labels[port_edge[v, j]] for j in range(4) if j not in a]
    else:
        L = [labels[k] for k in adj[v] if colors[k] == red]
        R = [labels[k] for k in adj[v] if colors[k] == blue]
    assert len(L) == len(R) == 2 and separated(L, R), (v, L, R)

# This graph meets the draft's cut bound, independently of the formal coordinates.
minimum = min(sum((a in S) != (b in S) for a, b in labels)
              for k in range(2, len(V) // 2 + 1)
              for S in map(set, combinations(V, k)))
assert minimum == 6

red_formal = set(red + ("10",))
blue_formal = set(blue + ("01",))
coeffs = {}
for v in V:
    if v in red_formal:
        coeffs[v] = (F(0), F(0))
    elif v in blue_formal:
        coeffs[v] = (F(1), F(0))
    else:
        p = F(0) if v in red_rows[0] else next(labels[e] for e in adj[v] if labels[e] < 0)
        q = F(0) if v in blue_cols[0] else next(labels[e] for e in adj[v] if labels[e] > 0)
        m = q / (q - p)
        coeffs[v] = (m, -m * p)
assert all(coeffs[a][0]*x + coeffs[a][1] == coeffs[b][0]*x + coeffs[b][1]
           for (a, b), x in labels.items())

def rank(W):
    matrix = []
    for (a, b), x in labels.items():
        if a not in W or b not in W:
            continue
        row = [F(0)] * (2 * len(W))
        i, j = W.index(a), W.index(b)
        row[2*i:2*i+2] = (x, F(1))
        row[2*j:2*j+2] = (-x, F(-1))
        matrix.append(row)
    r = 0
    for j in range(2 * len(W)):
        pivot = next((k for k in range(r, len(matrix)) if matrix[k][j]), None)
        if pivot is None:
            continue
        matrix[r], matrix[pivot] = matrix[pivot], matrix[r]
        b = matrix[r]
        for k in range(r + 1, len(matrix)):
            a = matrix[k]
            if a[j]:
                q = a[j] / b[j]
                matrix[k] = [v - q*w for v, w in zip(a, b)]
        r += 1
    return r

r = rank(V)
deleted = [rank([v for v in V if v != u]) for u in V]
assert r <= 2*len(V) - 3 and all(s <= r - 2 for s in deleted)
print("useful empty cell: supports", len(V), "contacts", len(labels),
      "minimum cut", minimum, "rank", r, "ranks deleting one", deleted)
