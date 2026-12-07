"""Exact negative certificates for small abscissa palettes and ordered flag searches."""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import comb, prod
from pathlib import Path
from random import Random
import runpy


CORE = runpy.run_path(str(Path(__file__).resolve().parents[1] / "replay.py"))
PALETTE = runpy.run_path(str(Path(__file__).with_name("static_palette.py")))["nine_levels"]

PALETTE_CONTROLS = (
    (
        "complete_five",
        (((1, 2), (3, 4)), ((0, 2), (3, 4)), ((0, 3), (1, 4)),
         ((0, 1), (2, 4)), ((0, 2), (1, 3))),
        (3, 2, 0, 4, 1), (-8, -7, 0, 0, -8), 92,
    ),
    (
        "octahedron",
        (((2, 3), (4, 5)), ((2, 3), (4, 5)), ((0, 1), (4, 5)),
         ((0, 1), (4, 5)), ((0, 3), (1, 2)), ((0, 2), (1, 3))),
        (-10, -16, -20, 12, 20, 19), (15, 22, -13, 29, -22, 21), 808,
    ),
)


def incidence_tree_sign(n, edges):
    matrix = [[int(u == i)-int(v == i) for i in range(n-1)] for u, v in edges]
    sign = 1
    while matrix:
        leaf = None
        for column in range(len(matrix)):
            hits = [row for row, values in enumerate(matrix) if values[column]]
            if len(hits) == 1:
                leaf = hits[0], column
                break
        if leaf is None:
            return 0
        row, column = leaf
        sign *= (-1)**(row+column)*matrix[row][column]
        matrix.pop(row)
        for values in matrix:
            values.pop(column)
    return sign


def determinant_terms(n, edges):
    """Laplace expansion of the pinned square matrix along the slope columns."""
    indices = range(len(edges))
    terms = {}
    for chosen in combinations(indices, n-1):
        left = incidence_tree_sign(n, [edges[i] for i in chosen])
        if not left:
            continue
        right = incidence_tree_sign(n, [e for i, e in enumerate(edges) if i not in chosen])
        if right:
            terms[chosen] = (-1)**sum(chosen)*left*right
    return terms


def strict_palettes(profile, edges, size):
    """Enumerate exactly the scalar assignments passing all strict block comparisons."""
    index = {e: i for i, e in enumerate(edges)}
    rows = [[[index[CORE["contact"](v, w)] for w in group] for group in groups]
            for v, groups in profile.items() if len(groups) == 2]
    labels = [-1]*len(edges)

    def extend(i):
        if i == len(edges):
            yield tuple(labels)
            return
        for level in range(size):
            labels[i] = level
            for first, second in rows:
                a, b = [[labels[j] for j in group if labels[j] >= 0]
                        for group in (first, second)]
                if a and b and not (max(a) < min(b) or max(b) < min(a)):
                    break
            else:
                yield from extend(i+1)
        labels[i] = -1

    yield from extend(0)


def homographic_coefficients(coefficients):
    """Expand (1+z)^d times p((1+2z)/(1+z))."""
    degree = len(coefficients)-1
    out = [0]*(degree+1)
    for i, a in enumerate(coefficients):
        for j in range(i+1):
            for k in range(degree-i+1):
                out[j+k] += a*comb(i, j)*2**j*comb(degree-i, k)
    return out


def palette_obstruction(blocks, slopes, offsets, expected):
    profile = dict(enumerate(blocks))
    n = len(blocks)
    edges = CORE["contacts"](profile)
    bank = []
    for choice in combinations(range(len(edges)), 2*n-2):
        terms = determinant_terms(n, tuple(edges[i] for i in choice))
        if terms:
            bank.append((choice, {tuple(choice[j] for j in a): c
                                  for a, c in terms.items()}))
    certificates = []
    for palette in strict_palettes(profile, edges, 4):
        for choice, terms in bank:
            coefficients = [0]*n
            for term, c in terms.items():
                values = [palette[i] for i in term]
                if 0 not in values:
                    coefficients[values.count(2)] += c*2**values.count(3)
            if not any(coefficients):
                continue
            transformed = homographic_coefficients(coefficients)
            if min(transformed) >= 0 or max(transformed) <= 0:
                # Validate the coefficient computation against direct elimination.
                row_edges = tuple(edges[i] for i in choice)
                sample = (Q(0), Q(1), Q(3, 2), Q(2))
                actual = CORE["tree_determinant"](
                    list(reversed(range(n))), {e: sample[palette[i]]
                                               for e, i in zip(row_edges, choice, strict=True)})
                computed = sum(v*sample[2]**k for k, v in enumerate(coefficients))
                assert actual == computed != 0
                certificates.append((palette, choice, tuple(transformed)))
                break
        else:
            raise AssertionError("missing continuous four-level obstruction")
    assert len(certificates) == expected
    lines = {i: (Q(s), Q(-1), Q(b))
             for i, (s, b) in enumerate(zip(slopes, offsets, strict=True))}
    assert CORE["GEOMETRY"]["generic"](lines)
    assert CORE["separates"](profile, CORE["coordinates"](lines, edges))
    return CORE["compact_record"](profile, lines, {}) | {
        "four_level_assignments_with_certificates": len(certificates),
        "static_three_level_assignments": sum(1 for _ in strict_palettes(profile, edges, 3)),
        "minor_certificate_sha256": sha256(json.dumps(certificates).encode()).hexdigest(),
        "first_certificate": certificates[0],
    }


def directional_value(terms, scalar):
    return sum(c*prod(scalar[e] for e in chosen) for chosen, c in terms.items())


def signed_flags_control():
    edges = ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4))
    terms = determinant_terms(5, edges)
    assert len(terms) == 28 and all(abs(c) == 1 for c in terms.values())
    order = (0, 1, 3, 4, 5, 6, 7, 2)
    signs = Counter()
    for choices in product((False, True), repeat=len(edges)):
        remaining = list(order)
        values = [0]*len(edges)
        for exponent, high in zip(reversed(range(len(edges))), choices, strict=True):
            edge = remaining.pop(-1 if high else 0)
            values[edge] = (1 if high else -1)*2**(2**exponent)
        actual = CORE["tree_determinant"](list(range(4, -1, -1)),
                                          dict(zip(edges, map(Q, values), strict=True)))
        assert actual == directional_value(terms, values) != 0
        signs[1 if actual > 0 else -1] += 1
    assert len(signs) == 1
    flat = (0, 1, 7, 2, 3, 4, 5, 6)
    other = (0, 3, 14, 4, 5, 9, 10, 11)
    a, b = [dict(zip(edges, map(Q, values), strict=True)) for values in (flat, other)]
    keys = [edges[i] for i in order]
    assert all(a[e] < a[f] and b[e] < b[f] for e, f in zip(keys, keys[1:]))
    low, high = directional_value(terms, flat), directional_value(terms, other)
    assert low*high < 0 and (1 if low > 0 else -1) in signs
    return {"edges": edges, "order": order, "tested_flags": sum(signs.values()),
            "flag_signs": dict(signs), "two_integer_assignments": [flat, other],
            "determinants": [low, high], "monomials": len(terms)}


def algebraic_parameter_control():
    profile = {0: ((1,), (2, 3)), 1: ((0,), (2, 3)),
               2: ((1,), (0, 3)), 3: ((1,), (0, 2))}
    edges = CORE["contacts"](profile)

    def labels(u):
        return dict(zip(edges, (Q(0), Q(1), Q(2), u-1, 4-2*u, Q(3)), strict=True))

    # All square minors have degree <=3. Four distinct evaluations prove
    # the displayed identity for the only full pinned determinant of K4.
    for u in map(Q, range(4)):
        assert CORE["tree_determinant"](range(4), labels(u)) == 2*u*u-4
    u = Q(99, 70)
    lines = {i: (s, Q(-1), b) for i, (s, b) in
             enumerate(((Q(0), Q(0)), (Q(1), Q(0)), (-1/u, 1/u), (-u, 2*u)))}
    assert CORE["GEOMETRY"]["generic"](lines)
    assert CORE["separates"](profile, CORE["coordinates"](lines, edges))
    return CORE["compact_record"](profile, lines, {}) | {
        "determinant_coefficients": [-4, 0, 2],
        "feasible_root_interval": ["7/5", "3/2"],
        "no_root_interval": ["1", "7/5"],
        "rational_layout_parameter": str(u),
    }


def nine_level_controls():
    rng = Random(20261207)
    records = {}
    for key, blocks, *_ in PALETTE_CONTROLS:
        profile = dict(enumerate(blocks))
        choices = []
        for blocks in profile.values():
            row = tuple(w for block in blocks for w in block)
            choices.append(sorted({tuple(sorted((tuple(sorted(order[:2])),
                                                  tuple(sorted(order[2:])))))
                                   for order in permutations(row)}))
        cases = (dict(enumerate(row)) for row in product(*choices))
        records[key] = check_nine_levels(cases)
    for side in (4, 7, 13):
        edges = CORE["torus"](side)
        profiles = (CORE["example_profile"](range(side**2), edges, rng) for _ in range(16))
        records[f"torus_{side}"] = check_nine_levels(profiles)
    return records


def check_nine_levels(profiles):
    count = max_height = total_cycles = 0
    for profile in profiles:
        values, proof = PALETTE(profile, CORE["topological"])
        assert CORE["separates"](profile, values)
        assert set(values) == set(CORE["contacts"](profile))
        assert set(values.values()) <= {0, -3, 3, -5, 5, -7, 7, -9, 9}
        count += 1
        max_height = max(max_height, proof["same_sign_height"])
        total_cycles += proof["directed_cycles"]
    return {"profiles": count, "maximum_same_sign_height": max_height,
            "directed_cycles": total_cycles}


def main():
    answer = {key: palette_obstruction(blocks, slopes, offsets, count)
              for key, blocks, slopes, offsets, count in PALETTE_CONTROLS}
    answer["two_ended_flags"] = signed_flags_control()
    answer["irrational_slice_parameter"] = algebraic_parameter_control()
    answer["nine_static_levels"] = nine_level_controls()
    print(json.dumps(answer, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
