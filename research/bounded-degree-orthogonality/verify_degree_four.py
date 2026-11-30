"""Exact rational placements of prefixes of the degree-four chain."""

from collections import Counter
from fractions import Fraction
import json
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "locally-finite-orthogonality"))
from verify_chain import (  # noqa: E402
    change_normal, change_point, choose_change, cross, direction, dot,
    exact_incidence, faithful,
)


GROUPS = {
    "source": "ekmx", "target": "njlb", "infinity": "endz", "kl": "kldt",
    "je": "jet", "tn": "tnmy", "xd": "xdy", "tx": "txz", "yz": "yzb", "mj": "mjd",
}
SOURCE = "emkx"
TARGET = "nljb"


def integral_ray(v):
    v = tuple(map(Fraction, v))
    denominator = lcm(*(x.denominator for x in v))
    return direction(tuple(int(denominator * x) for x in v))


def tile(s):
    points = {
        "e": (1, 0, 0), "n": (0, 1, 0), "k": (2, 0, 1), "m": (1, 0, 1),
        "x": (1 + s, 0, 1), "j": (0, 1, 1), "l": (0, 2, 1),
        "b": (0, s + 1 / s, 1), "d": (1, -1, 0), "t": (1, 1, 1),
        "y": (1, s, 1), "z": (s, -1, 0),
    }
    lines = {name: cross(points[p[0]], points[p[1]]) for name, p in GROUPS.items()}
    return points, lines


def verify(length):
    values = [Fraction(-2)]
    for _ in range(length):
        previous = values[-1]
        values.append(2 - previous - 1 / previous)
    values.reverse()

    points, lines, edges = {}, {}, set()
    changes = []
    # H takes a point (0,y,1) of the new target to (3-y,0,1)
    # on the old source. Its inverse transpose acts on line normals.
    toward_source = lambda v: (3 * v[2] - v[1], v[0], v[2])
    dual_to_source = lambda v: (-v[1], v[0], v[2] + 3 * v[1])
    operations = []
    for j in range(length):
        pp, nn = tile(values[j + 1])
        pp = {k: integral_ray(v) for k, v in pp.items()}
        nn = {k: integral_ray(v) for k, v in nn.items()}
        moves = ([(toward_source, dual_to_source), *operations] if j else operations)
        for point_move, line_move in moves:
            pp = {k: point_move(v) for k, v in pp.items()}
            nn = {k: line_move(v) for k, v in nn.items()}
        pp = {(j, k): integral_ray(v) for k, v in pp.items()}
        nn = {(j, k): integral_ray(v) for k, v in nn.items()}
        if j:
            for a, b in zip(SOURCE, TARGET, strict=True):
                assert points[j - 1, a] == pp[j, b]
            c, w, s, pp, nn = choose_change(points, lines, pp, nn)
            center = ("center", j - 1)
            points[center] = direction(c)
            for a, b in zip(SOURCE, TARGET, strict=True):
                old, new = (j - 1, a), (j, b)
                connector = ("wire", j - 1, a)
                lines[connector] = direction(cross(c, points[old]))
                assert dot(lines[connector], pp[new]) == 0
                edges.update((p, connector) for p in (old, new, center))
            operations = [*moves,
                          (lambda v, c=c, w=w, s=s: change_point(v, c, w, s),
                           lambda v, c=c, w=w, s=s: change_normal(v, c, w, s))]
            changes.append(s)
        points.update(pp)
        lines.update(nn)
        edges.update(((j, p), (j, l)) for l, group in GROUPS.items() for p in group)
    exact_incidence(points, lines, edges)
    dp = Counter(p for p, _ in edges)
    dl = Counter(l for _, l in edges)
    maximum_degree = max(*dp.values(), *dl.values())
    assert maximum_degree == 4
    return {"blocks": length, "vertices": len(points) + len(lines),
            "edges": len(edges), "maximum_degree": maximum_degree,
            "last_input": str(values[-1]),
            "first_output_bits": [values[0].numerator.bit_length(), values[0].denominator.bit_length()],
            "gluing_parameters": changes, "faithful_shear": list(faithful(points, lines, edges))}


if __name__ == "__main__":
    print(json.dumps({"prefixes": [verify(n) for n in (1, 2, 4, 8, 10)]}, indent=2))
