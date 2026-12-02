"""Graph instances and three exact certificate formats for the half threshold."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt

from bounds import Interval, exp_interval


@dataclass(frozen=True)
class Graph:
    diagonal: tuple
    edges: tuple  # Each (i, j, weight) is stored once with i < j.

    def rows(self):
        result = [{i: d} for i, d in enumerate(self.diagonal)]
        for i, j, weight in self.edges:
            result[i][j] = -weight
        return result

    def product(self, vector):
        result = [d * a for d, a in zip(self.diagonal, vector)]
        for i, j, weight in self.edges:
            result[i] -= weight * vector[j]
            result[j] -= weight * vector[i]
        return result

    def energy(self, vector):
        return sum(a * product for a, product in zip(vector, self.product(vector)))

    def json(self):
        return {"d": [str(x) for x in self.diagonal],
                "edges": [[i, j, str(w)] for i, j, w in self.edges]}


def instance(family, n, scenario):
    if family == "chain":
        pairs = [(i, i + 1) for i in range(n - 1)]
    elif family == "grid":
        width = isqrt(n)
        assert width**2 == n
        pairs = [(i, i + 1) for i in range(n) if i % width != width - 1]
        pairs += [(i, i + width) for i in range(n - width)]
    elif family == "dense":
        pairs = list(combinations(range(n), 2))
    else:
        raise ValueError(f"unknown family: {family}")
    edges = [(i, j, Q(1 + (11 * i + 7 * j) % 9, 8)) for i, j in sorted(pairs)]
    candidate = (tuple(Q(1) for _ in range(n)) if scenario == "laplacian"
                 else tuple(Q(4 + (13 * i) % 9, 8) for i in range(n)))
    weighted_neighbors = [Q(0) for _ in range(n)]
    for i, j, weight in edges:
        weighted_neighbors[i] += weight * candidate[j]
        weighted_neighbors[j] += weight * candidate[i]
    diagonal = tuple(s / a for s, a in zip(weighted_neighbors, candidate))
    if scenario == "heavier_edge":
        k = len(edges) // 2
        i, j, w = edges[k]
        edges[k] = (i, j, w + Q(1, 32))
    elif scenario not in ("laplacian", "scaled"):
        raise ValueError(f"unknown scenario: {scenario}")
    return Graph(diagonal, tuple(edges)), candidate


def in_common_log_box(vector):
    """[1/2, 2] is inside [exp(-1), exp(1)] since exp(1) > 2."""
    return all(Q(1, 2) <= a <= 2 for a in vector)


def local_certificate(graph, candidate):
    assert len(candidate) == len(graph.diagonal) and min(candidate) > 0
    residual = graph.product(candidate)
    if min(residual) >= 0:
        verdict = "proved"
    elif (in_common_log_box(candidate)
          and sum(a * r for a, r in zip(candidate, residual)) < 0):
        verdict = "refuted"
    else:
        verdict = "unknown"
    return {"method": "local", "verdict": verdict, "candidate": [str(a) for a in candidate]}


def verify_local(graph, certificate):
    candidate = tuple(map(Q, certificate["candidate"]))
    return (len(candidate) == len(graph.diagonal) and min(candidate) > 0
            and local_certificate(graph, candidate) == certificate)


def interval_certificate(graph):
    scores = exp_interval(Interval(Q(-2), Q(2)))
    foreground = scores.scaled(sum(graph.diagonal))
    background = scores.scaled(2 * sum(weight for _, _, weight in graph.edges))
    endpoints = Interval(foreground.lo / (foreground.lo + background.hi),
                         foreground.hi / (foreground.hi + background.lo))
    verdict = "proved" if endpoints.lo >= Q(1, 2) else "unknown"
    return {"method": "interval", "verdict": verdict, "output": endpoints.json()}


def eliminate(rows, pivot, off_diagonal):
    multipliers = [value / pivot for _, value in off_diagonal]
    for position, ((i, _), multiplier) in enumerate(zip(off_diagonal, multipliers)):
        for j, value in off_diagonal[position:]:
            updated = rows[i].get(j, 0) - multiplier * value
            if updated:
                rows[i][j] = updated
            else:
                rows[i].pop(j, None)


def ldl_certificate(graph):
    """Natural-order sparse, rational LDL without pivoting on a nonzero diagonal."""
    rows = graph.rows()
    transcript = []
    classification = "psd"
    for i, row in enumerate(rows):
        pivot = row.get(i, Q(0))
        off_diagonal = sorted((j, a) for j, a in row.items() if j > i)
        transcript.append([str(pivot), [[j, str(value)] for j, value in off_diagonal]])
        rows[i] = {}
        if pivot < 0 or (pivot == 0 and off_diagonal):
            classification = "indefinite"
            break
        if pivot > 0:
            eliminate(rows, pivot, off_diagonal)
    return {"method": "ldl", "global_verdict": classification, "steps": transcript}


def verify_ldl(graph, certificate):
    rows = graph.rows()
    for i, (diagonal, entries) in enumerate(certificate["steps"]):
        if i >= len(rows):
            return False
        pivot = Q(diagonal)
        actual = [(j, Q(value)) for j, value in entries]
        expected = sorted((j, value) for j, value in rows[i].items() if j > i)
        if pivot != rows[i].get(i, 0) or actual != expected:
            return False
        rows[i] = {}
        if pivot < 0 or (pivot == 0 and actual):
            return (certificate["global_verdict"] == "indefinite"
                    and i + 1 == len(certificate["steps"]))
        if pivot > 0:
            eliminate(rows, pivot, actual)
    return certificate["global_verdict"] == "psd" and len(certificate["steps"]) == len(rows)
