#!/usr/bin/env python3
"""Exact arithmetic certificates for entrywise rank-two Gram approximation.

The input is a JSON list of rational edge correlations and the postfix
operators "S" (series) and "P" (parallel). Each correlation introduces
one two-terminal edge. Operators pop the right and then the left operand.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import itertools
import json
from pathlib import Path
import random


@dataclass(frozen=True)
class Node:
    left: int
    right: int
    operation: str
    correlation: Q | None = None


def parse(tokens):
    nodes, stack = [], []
    for token in tokens:
        if not isinstance(token, str):
            raise ValueError("each token must be a string")
        if token in ("S", "P"):
            if len(stack) < 2:
                raise ValueError("a composition requires two operands")
            right, left = stack.pop(), stack.pop()
            node = Node(left, right, token)
        else:
            node = Node(-1, -1, "edge", Q(token))
        stack.append(len(nodes))
        nodes.append(node)
    if len(stack) != 1:
        raise ValueError("expected one postfix expression")
    return nodes


def graph_layout(nodes):
    """Enumerate actual vertices (terminals 0,1) and oriented leaf edges."""
    next_vertex = 2
    edges = []
    stack = [(len(nodes) - 1, 0, 1)]
    while stack:
        index, source, target = stack.pop()
        node = nodes[index]
        if node.operation == "edge":
            edges.append((source, target, node.correlation))
        elif node.operation == "S":
            pivot = next_vertex
            next_vertex += 1
            stack.extend([(node.right, pivot, target), (node.left, source, pivot)])
        else:
            stack.extend([(node.right, source, target), (node.left, source, target)])
    return next_vertex, edges


def arctan_inverse_bounds(den, tol):
    term, total, j = Q(1, den), Q(0), 0
    while True:
        total += term
        term *= -Q(2 * j + 1, (2 * j + 3) * den * den)
        if abs(term) <= tol:
            return min(total, total + term), max(total, total + term)
        j += 1


def pi_lower(tol):
    a_lower, _ = arctan_inverse_bounds(5, tol / 20)
    _, b_upper = arctan_inverse_bounds(239, tol / 20)
    return 16 * a_lower - 4 * b_upper


def sine_cosine(x, tol):
    """Rational Taylor approximants at 0 <= x < 2."""
    c_term, s_term = Q(1), x
    cosine, sine = Q(0), Q(0)
    j = 0
    while True:
        cosine += c_term
        sine += s_term
        c_term *= -x * x / ((2 * j + 1) * (2 * j + 2))
        s_term *= -x * x / ((2 * j + 2) * (2 * j + 3))
        if max(abs(c_term), abs(s_term)) <= tol:
            return sine, cosine
        j += 1


def next_power_of_two(ratio):
    whole = (ratio.numerator + ratio.denominator - 1) // ratio.denominator
    return 1 << max(0, (whole - 1).bit_length())


def circle_mesh(size, eta):
    """Rational unit representatives within eta of the uniform circle grid."""
    if size < 4 or size & (size - 1) or not 0 < eta <= Q(1, 8):
        raise ValueError("invalid mesh size or accuracy")
    tol = eta / 32
    low_pi = pi_lower(tol)
    scale = next_power_of_two(4 / eta)
    first_quadrant = []
    for k in range(size // 4):
        sine, cosine = sine_cosine(low_pi * Q(2 * k, size), tol)
        t = Q((scale * sine) // (1 + cosine), scale)
        first_quadrant.append(((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)))
    points = []
    for quarter in range(4):
        for x, y in first_quadrant:
            points.append(((x, y), (-y, x), (-x, -y), (y, -x))[quarter])
    return points


def naive_sumset(a, b, size):
    return {(i + j) % size for i in a for j in b}


def packed_sumset(a, b, size):
    """Exact cyclic support convolution via integer multiplication."""
    if not a or not b:
        return set()
    width = (size.bit_length() + 7) // 8

    def packed(values):
        digits = bytearray(size * width)
        for position in values:
            digits[position * width] = 1
        return int.from_bytes(digits, "little")

    product = (packed(a) * packed(b)).to_bytes((2 * size - 1) * width, "little")
    return {
        k % size for k in range(2 * size - 1)
        if any(product[k * width:(k + 1) * width])
    }


def reachability(nodes, cosine, threshold, sumset=packed_sumset):
    states = []
    for node in nodes:
        if node.operation == "edge":
            state = {k for k, q in enumerate(cosine) if abs(q - node.correlation) <= threshold}
        elif node.operation == "P":
            state = states[node.left] & states[node.right]
        else:
            state = sumset(states[node.left], states[node.right], len(cosine))
        states.append(state)
    return states


def choose_labels(nodes, states, size):
    labels = [0, min(states[-1])]
    stack = [(len(nodes) - 1, 0, 1)]
    while stack:
        index, u, v = stack.pop()
        node = nodes[index]
        if node.operation == "edge":
            continue
        if node.operation == "P":
            stack.extend([(node.right, u, v), (node.left, u, v)])
            continue
        delta = (labels[v] - labels[u]) % size
        split = min(a for a in states[node.left] if (delta - a) % size in states[node.right])
        pivot = len(labels)
        labels.append((labels[u] + split) % size)
        stack.extend([(node.right, pivot, v), (node.left, u, pivot)])
    return labels


def coordinate_error(edges, labels, mesh):
    def edge_error(u, v, c):
        x, y = mesh[labels[u]]
        s, t = mesh[labels[v]]
        return abs(x * s + y * t - c)

    return max(edge_error(u, v, c) for u, v, c in edges)


def setup(tokens, epsilon):
    if not 0 < epsilon <= 2:
        raise ValueError("epsilon must be in (0, 2]")
    nodes = parse(tokens)
    vertex_count, edges = graph_layout(nodes)
    floor = max(Q(0), max(abs(c) - 1 for _, _, c in edges))
    size = next_power_of_two(32 / epsilon)
    mesh = circle_mesh(size, epsilon / 16)
    cosine = [point[0] for point in mesh]
    return nodes, vertex_count, edges, floor, mesh, cosine


def solve(tokens, epsilon):
    nodes, _, edges, floor, mesh, cosine = setup(tokens, epsilon)
    lower, upper = floor, floor + 2
    states = reachability(nodes, cosine, lower)
    if states[-1]:
        upper = lower
        rejected = None
    else:
        states = reachability(nodes, cosine, upper)
        while upper - lower > epsilon / 4:
            midpoint = (lower + upper) / 2
            tested = reachability(nodes, cosine, midpoint)
            if tested[-1]:
                upper, states = midpoint, tested
            else:
                lower = midpoint
        rejected = lower
    labels = choose_labels(nodes, states, len(mesh))
    lower_bound = floor
    if rejected is not None:
        lower_bound = max(floor, rejected - epsilon / 16 - Q(8, len(mesh)))
    return {
        "delta": str(epsilon),
        "mesh_size": len(mesh),
        "rejected_threshold": str(rejected) if rejected is not None else None,
        "lower": str(lower_bound),
        "upper": str(coordinate_error(edges, labels, mesh)),
        "labels": labels,
    }


def verify(tokens, epsilon, certificate, *, fast=False):
    """Recompute rational witness and replay an empty-table certificate."""
    nodes, size, edges, floor, mesh, cosine = setup(tokens, epsilon)
    if Q(certificate["delta"]) != epsilon or certificate["mesh_size"] != len(mesh):
        raise ValueError("mesh or tolerance mismatch")
    labels = certificate["labels"]
    if len(labels) != size or any(type(k) is not int or not 0 <= k < len(mesh) for k in labels):
        raise ValueError("invalid label assignment")
    upper = coordinate_error(edges, labels, mesh)
    rejected = certificate["rejected_threshold"]
    if rejected is None:
        lower = floor
    else:
        threshold = Q(rejected)
        sumset = packed_sumset if fast else naive_sumset
        if reachability(nodes, cosine, threshold, sumset)[-1]:
            raise ValueError("the rejected threshold has a feasible mesh assignment")
        lower = max(floor, threshold - epsilon / 16 - Q(8, len(mesh)))
    if Q(certificate["lower"]) != lower or Q(certificate["upper"]) != upper:
        raise ValueError("certificate bounds differ from their replay")
    if not lower <= upper <= lower + epsilon:
        raise ValueError("certificate misses the requested gap")
    return lower, upper


def brute_terminal_set(nodes, cosine, threshold):
    n, edges = graph_layout(nodes)
    size = len(cosine)
    result = set()
    for suffix in itertools.product(range(size), repeat=n - 1):
        labels = (0,) + suffix
        if all(abs(cosine[(labels[v] - labels[u]) % size] - c) <= threshold for u, v, c in edges):
            result.add(labels[1])
    return result


def multiply(left, right):
    a, b = left
    c, d = right
    return a * c - b * d, a * d + b * c


def conjugate(z):
    return z[0], -z[1]


def theta_paths():
    """Three two-edge paths, each pair compatible and the triple incompatible."""
    u = (Q(3, 5), Q(4, 5))
    v = (Q(5, 13), Q(12, 13))
    w = (Q(8, 17), Q(15, 17))
    paths, sets = [], []
    for x, y in ((u, v), (v, w), (w, u)):
        a, b = multiply(x, y), multiply(x, conjugate(y))
        # Verify the endpoint sets by enumeration in Q(i).
        sets.append({multiply(p, q) for p in (a, conjugate(a)) for q in (b, conjugate(b))})
        paths.append([str(a[0]), str(b[0]), "S"])
    return paths, sets


def self_test():
    rng = random.Random(20261203)
    for _ in range(240):
        size = rng.randrange(2, 70)
        a, b = ({i for i in range(size) if rng.getrandbits(1)} for _ in range(2))
        assert packed_sumset(a, b, size) == naive_sumset(a, b, size)
    finite_graphs = 0
    cosine = [Q(1), Q(0), Q(-1), Q(0)]
    for _ in range(100):
        nodes = parse(["0", str(rng.randrange(-2, 3)), rng.choice(("S", "P")),
                       str(rng.randrange(-2, 3)), str(rng.randrange(-2, 3)),
                       rng.choice(("S", "P")), rng.choice(("S", "P"))])
        threshold = Q(rng.randrange(0, 5), 2)
        assert reachability(nodes, cosine, threshold)[-1] == brute_terminal_set(nodes, cosine, threshold)
        finite_graphs += 1
    paths, sets = theta_paths()
    assert all(a & b for a, b in itertools.combinations(sets, 2))
    assert not set.intersection(*sets)
    theta = paths[0] + paths[1] + ["P"] + paths[2] + ["P"]
    cases = [("path", ["1/3", "-1/7", "S"], Q(1, 4)),
             ("outside_box", ["12"], Q(1, 4)),
             ("zero_triangle", ["0", "0", "S", "0", "P"], Q(1, 8)),
             ("theta", theta, Q(1, 32))]
    rows = {}
    for name, tokens, epsilon in cases:
        cert = solve(tokens, epsilon)
        assert verify(tokens, epsilon, cert) == (Q(cert["lower"]), Q(cert["upper"]))
        rows[name] = cert
    assert Q(rows["zero_triangle"]["lower"]) > 0
    assert Q(rows["theta"]["lower"]) > 0
    cert = rows["theta"]
    rejected = 0
    for bad in (
        dict(cert, rejected_threshold="3"),
        dict(cert, lower="1/2"),
        dict(cert, upper="0"),
        dict(cert, mesh_size=cert["mesh_size"] * 2),
        dict(cert, labels=[cert["mesh_size"]] * len(cert["labels"])),
    ):
        try:
            verify(theta, Q(1, 32), bad, fast=True)
        except ValueError:
            rejected += 1
    assert rejected == 5
    return {"sumset_cross_checks": 240, "brute_mesh_graph_checks": finite_graphs,
            "altered_certificates_rejected": rejected, "theta_tokens": theta, "certificates": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path, nargs="?")
    parser.add_argument("--epsilon", type=Q, default=Q(1, 8))
    parser.add_argument("--check", type=Path)
    parser.add_argument("--fast", action="store_true", help="use packed sumsets for the lower proof replay")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        result = self_test()
    else:
        if args.graph is None:
            parser.error("provide the postfix graph file")
        graph = json.loads(args.graph.read_text())
        if args.check:
            certificate = json.loads(args.check.read_text())
            lower, upper = verify(graph, args.epsilon, certificate, fast=args.fast)
            result = {"verified": True, "lower": str(lower), "upper": str(upper)}
        else:
            result = solve(graph, args.epsilon)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
