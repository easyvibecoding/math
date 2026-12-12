"""Exact checks for the rooted construction and the reduced obstruction lemma."""
from itertools import permutations, product
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run without Python optimization.")

HERE = Path(__file__).resolve().parent
THREE = range(3)
PIECES = ("wabcd", "wabcd", "xpbczuv")
# The order of the two letters within each edge matters for the pair.
FAN = dict(wa="00", wb="00", ab="11", wc="10", wd="10", cd="11")
SEVEN = dict(px="00", pb="10", xc="00", bc="11", xz="11", bz="00",
             cz="00", xu="10", xv="10", zu="21", zv="22", uv="21")


def check_lean_pairs(lean, i, pairs):
    """Check the edge order, endpoints and literal values used in Lean."""
    kind = "Fan" if i < 2 else "Seven"
    fields = lean.split("structure " + kind + "Edges ", 1)[1].split("\n\n", 1)[0]
    assert re.findall(r"^  (\w+) : β$", fields, re.MULTILINE) == list(pairs)
    relation = lean.split("def " + kind + ".valid ", 1)[1].split("\n\n", 1)[0]
    slots = re.findall(r"R e\.(\w+) (?:t\.)?(\w) t\.(\w)", relation)
    assert [(u + v, u + v) for u, v in pairs] == [(e, u + v) for e, u, v in slots]
    literal = lean.split("def block" + kind + " ", 1)[1].split("⟨", 1)[1].split("⟩", 1)[0]
    digits = re.findall(r"\(([i012]), ([012])\)", literal)
    assert [(a + b).replace("i", str(i)) for a, b in digits] == list(pairs.values())


def construct():
    pieces = []
    first = 1
    tex = (HERE / "paper.tex").read_text(encoding="utf-8")
    lean = (HERE / "PlanarGap.lean").read_text(encoding="utf-8")
    for i, vertices in enumerate(PIECES):
        numbering = {"r": 0, **dict(zip(vertices, range(first, first + len(vertices)), strict=True))}
        first += len(vertices)
        spokes = vertices if i < 2 else "xpbc"
        table = FAN if i < 2 else SEVEN
        # Cross-check both lines of each internal table in the manuscript.
        assert " & ".join(table) + r" \\" in tex
        assert r"\hline & " + " & ".join(table.values()) in tex
        pairs = {"r" + v: str(i) + "2" for v in spokes} | table
        check_lean_pairs(lean, i, pairs)
        edges = [(numbering[u], numbering[v], int(a), int(b))
                 for (u, v), (a, b) in pairs.items()]
        assert len(edges) == (11 if i < 2 else 16)
        # Check the deletion order with the root still present.
        current = set(pairs)
        order = "abcdw" if i < 2 else "vupbcxz"
        for v in order:
            incident = {e for e in current if v in e}
            assert len(incident) <= 3
            current -= incident
        assert not current
        pieces.append((tuple(numbering.values())[1:], edges))
    rows = [e for _, edges in pieces for e in edges]
    assert rows == [tuple(map(int, row.split())) for row in
                    (HERE / "edges.txt").read_text().splitlines()]
    assert {v for e in rows for v in e[:2]} == set(range(18))
    assert len(rows) == len({frozenset(e[:2]) for e in rows}) == 38
    assert all(u != v and a in THREE and b in THREE for u, v, a, b in rows)
    print("vertices 18, distinct edges 38, deletion degree at most 3")
    print("edge list agrees with TeX internal tables and Lean obstruction")
    return pieces


def check_obstruction(pieces):
    private_hits = set()
    for root in THREE:
        counts = []
        for i, (vertices, edges) in enumerate(pieces):
            extensions = 0
            for values in product(THREE, repeat=len(vertices)):
                f = dict(zip(vertices, values, strict=True))
                f[0] = root
                violations = [e for e in edges if (f[e[0]], f[e[1]]) == e[2:]]
                if not violations:
                    extensions += 1
                elif len(violations) == 1 and root == i:
                    private_hits.add(violations[0])
            counts.append(extensions)
        assert [n == 0 for n in counts] == [root == i for i in THREE]
        print("root", root, "extensions in F0 F1 H", *counts)
    # Other pieces have positive counts at each target root. Hence each
    # single violation also occurs alone in a full assignment of G.
    assert len(private_hits) == 38
    print("edges violated alone in the displayed obstruction", len(private_hits))


def check_reduction():
    binary = range(2)
    # Each restriction covers some of the 24 assignments; bit j records
    # whether assignment j violates the indicated ordered pair.
    assignments = list(product(binary, binary, binary, THREE))
    positions = [(0, 1), (0, 2), (1, 2), (0, 3), (0, 3), (1, 3), (2, 3)]
    masks = []
    for u, v in positions:
        possibilities = {None: 0}
        for pair in product(binary, THREE if v == 3 else binary):
            possibilities[pair] = sum(1 << j for j, a in enumerate(assignments)
                                      if (a[u], a[v]) == pair)
        masks.append(possibilities)
    full = (1 << len(assignments)) - 1
    failures = set()
    count = 0
    for pairs in product(*masks):
        count += 1
        covered = 0
        for p, options in zip(pairs, masks, strict=True):
            covered |= options[p]
        if covered == full:
            failures.add(pairs)
    predicted = {
        ((x, b), (x, d), (1-b, 1-d), (1-x, u), (1-x, v), (b, z), (d, z))
        for x, b, d in product(binary, repeat=3)
        for z, u, v in permutations(THREE)
    }
    assert count == 5**3 * 7**4 and len(predicted) == 48 and failures == predicted
    print("reduced prescriptions", count, "failures", len(failures),
          "symmetric difference with (1)", len(predicted ^ failures))


if __name__ == "__main__":
    check_obstruction(construct())
    check_reduction()
