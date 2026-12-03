"""Check explicit error and separation witnesses with rational arithmetic."""

import json
import runpy
from fractions import Fraction
from itertools import combinations
from pathlib import Path

base = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                         "orthogonal-cycle-obstructions" / "verify.py"))
cross, dot, graph_edges, outer_rail = (
    base[name] for name in ("cross", "dot", "graph_edges", "outer_rail")
)


def even_outer(m, t):
    r = [1 << j for j in range(m // 2)]
    outer = []
    for i, a in enumerate(r):
        b = r[(i + 1) % len(r)]
        outer.extend([(1, t * t * a * a, t * a),
                      (t * t * a * b, 1, -t * (a + b))])
    return outer


def make_witness(m, t):
    outer = even_outer(m, t) if not m % 2 else outer_rail(m)[0]
    caps = [cross(u, outer[(i + 1) % m]) for i, u in enumerate(outer)]
    inner = [
        tuple(a + (-1 if i % 2 else 1) * t * b
              for a, b in zip(u, outer[(i + 1) % m]))
        for i, u in enumerate(outer)
    ]
    return outer + inner + caps


def check_witness(m, t, vectors):
    if len(vectors) != 3 * m or any(len(u) != 3 or not any(u) for u in vectors):
        raise ValueError("expected nonzero three-dimensional representatives")
    norm = [dot(u, u) for u in vectors]

    def overlap_sq(i, j):
        return Fraction(dot(vectors[i], vectors[j]) ** 2, norm[i] * norm[j])

    delta_sq = min(1 - overlap_sq(i, j) for i, j in combinations(range(3 * m), 2))
    edges = graph_edges(m)
    protected = [(i, j) for i, j in edges if not (m <= i < 2 * m and m <= j < 2 * m)]
    if any(dot(vectors[i], vectors[j]) for i, j in protected):
        raise ValueError("a protected edge is not orthogonal")
    separation_divisor = 16 if m % 2 else 2
    if delta_sq < (t / separation_divisor) ** 2:
        raise ValueError("rays do not have the stated separation")
    eps_sq = max(overlap_sq(i, j) for i, j in edges)
    if 16 * eps_sq < delta_sq ** 3:
        raise ValueError("violates the protected cubic theorem")
    if m % 2 == 0 and eps_sq > (2 ** m * t ** 3) ** 2:
        raise ValueError("even example exceeds its checked cubic error")
    if m % 2 and eps_sq > (4 * t) ** 2:
        raise ValueError("odd example exceeds its checked linear error")
    return {
        "m": m,
        "t": str(t),
        "certified_delta_lower": str(t / separation_divisor),
        "eps_sq": str(eps_sq),
        "delta_sq": str(delta_sq),
    }


def main():
    cases = []
    for m in (5, 6, 7, 8, 10, 14):
        for k in (10, 14, 20):
            t = Fraction(1, 2 ** k)
            cases.append(check_witness(m, t, make_witness(m, t)))
    t = Fraction(1, 2 ** 14)
    corrupt = make_witness(6, t)
    corrupt[1] = (1, 0, 0)
    try:
        check_witness(6, t, corrupt)
    except ValueError:
        pass
    else:
        raise ArithmeticError("modified protected edge was accepted")
    print(json.dumps({"cases": cases, "modified_witness_rejected": True}, indent=2,
                     ensure_ascii=False))


if __name__ == "__main__":
    main()
