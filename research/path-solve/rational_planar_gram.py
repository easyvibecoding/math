"""Verify a sign certificate for planar Gram completion of a rational partial matrix."""

from collections import deque
from fractions import Fraction
from math import isqrt


def rational_square_root(value):
    numerator = isqrt(value.numerator)
    denominator = isqrt(value.denominator)
    if numerator**2 == value.numerator and denominator**2 == value.denominator:
        return Fraction(numerator, denominator)
    return None


def cycle_accepts(phases):
    """Check product one using unnormalized (real, radicand, sign) phases."""
    groups = {}
    sign = 1
    for real, radicand, direction in phases:
        if radicand == 0:
            sign *= 1 if real > 0 else -1
            continue
        for representative, (a, b) in groups.items():
            ratio = rational_square_root(radicand / representative)
            if ratio is not None:
                imag = direction * ratio
                groups[representative] = (a * real - b * imag * representative,
                                          a * imag + b * real)
                break
        else:
            groups[radicand] = (real, Fraction(direction))
    imaginary = 0
    for a, b in groups.values():
        if a and b:
            return False
        if b:
            imaginary += 1
        sign *= 1 if (a or b) > 0 else -1
    return imaginary % 2 == 0 and sign * (-1)**(imaginary // 2) == 1


def verify_planar_gram(diagonal, edges, signs):
    """Check rational data and the orientation signs on every fundamental cycle.

    Each edge is (first index, second index, inner product). Its sign is the
    sign of the oriented angle from the first vector to the second one.
    """
    nodes = len(diagonal)
    if len(edges) != len(signs) or any(value < 0 for value in diagonal):
        return False
    adjacency = [[] for _ in diagonal]
    phases = {}
    for k, ((i, j, real), direction) in enumerate(zip(edges, signs, strict=True)):
        if not (0 <= i < nodes and 0 <= j < nodes and i != j and direction in (-1, 1)):
            return False
        radicand = Fraction(diagonal[i]) * diagonal[j] - Fraction(real)**2
        if radicand < 0:
            return False
        if diagonal[i] == 0 or diagonal[j] == 0:
            continue
        phases[k] = (Fraction(real), radicand, direction)
        adjacency[i].append((j, k, -1))
        adjacency[j].append((i, k, 1))

    parent = {}
    tree_edges = set()
    for root in range(nodes):
        if root in parent:
            continue
        parent[root] = None
        pending = deque([root])
        while pending:
            vertex = pending.popleft()
            for neighbor, edge, direction in adjacency[vertex]:
                if neighbor in parent:
                    continue
                parent[neighbor] = (vertex, edge, direction)
                tree_edges.add(edge)
                pending.append(neighbor)

    def phase(edge, direction):
        real, radicand, sign = phases[edge]
        return real, radicand, sign * direction

    def towards_root(vertex, orientation):
        while parent[vertex] is not None:
            vertex, edge, direction = parent[vertex]
            yield phase(edge, orientation * direction)

    for k in phases.keys() - tree_edges:
        i, j, _ = edges[k]
        closed_walk = (phase(k, 1), *towards_root(j, 1), *towards_root(i, -1))
        if not cycle_accepts(closed_walk):
            return False
    return True
