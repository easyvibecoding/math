"""Planar graph constructions and count recovery under edge stretching."""

from graph_counts import Graph


def subdivide(graph, length):
    if length < 1:
        raise ValueError("a path needs at least one edge")
    edges = []
    next_vertex = graph.order
    for start, end in graph.edges:
        path = (start, *range(next_vertex, next_vertex + length - 1), end)
        edges.extend(zip(path, path[1:]))
        next_vertex += length - 1
    return Graph(next_vertex, tuple(edges))


def fibonacci(index):
    a, b = 0, 1
    for _ in range(index):
        a, b = b, a + b
    return a


def recover_stretched_count(answer, edge_count, length):
    """Invert the common Fibonacci factor for either ordinary count."""
    modulus = fibonacci(length - 1)
    inverse = pow(fibonacci(length - 2), -edge_count, modulus)
    return (answer * inverse) % modulus


def maximum_wire(diamonds, stretch):
    """Return the interior, at-most-one-end modulus, and the two ports."""
    if diamonds < 0 or stretch < 1:
        raise ValueError("expected nonnegative diamonds and a positive stretch")
    a, b = 0, 1
    arcs = [(a, b)]
    next_vertex = 2
    for endpoint, reverse in ((a, False), (b, True)):
        branch = [(endpoint, next_vertex)]
        cursor = next_vertex
        next_vertex += 1
        for _ in range(diamonds):
            top, bottom, merge = range(next_vertex, next_vertex + 3)
            branch.extend(((cursor, top), (cursor, bottom), (top, merge), (bottom, merge)))
            cursor = merge
            next_vertex += 3
        arcs.extend((v, u) if reverse else (u, v) for u, v in branch)

    directed_paths = subdivide(Graph(next_vertex, tuple(arcs)), stretch)
    diagonal = tuple((2 * v, 2 * v + 1) for v in range(directed_paths.order))
    crossings = tuple((2 * u, 2 * v + 1) for u, v in directed_paths.edges)
    interior = Graph(2 * directed_paths.order, diagonal + crossings)
    modulus = 1 + stretch * ((1 << (diamonds + 2)) - 2)
    return interior, modulus, (2 * a + 1, 2 * b)


def replace_by_maximum_wires(graph, *, stretch):
    """Replace each edge by a wire whose modulus exceeds the original count."""
    interior, modulus, (left_port, right_port) = maximum_wire(len(graph.edges) + 1, stretch)
    edges = []
    offset = graph.order
    for u, v in graph.edges:
        edges.extend((offset + a, offset + b) for a, b in interior.edges)
        edges.extend(((u, offset + left_port), (offset + right_port, v)))
        offset += interior.order
    return Graph(offset, tuple(edges)), modulus, interior.order // 2


def attach_cycles_to_leaves(graph, cycle_length):
    """Attach a private even cycle to each leaf by one bridge."""
    if cycle_length < 4 or cycle_length % 2:
        raise ValueError("the cycle length must be even and at least four")
    edges = list(graph.edges)
    next_vertex = graph.order
    for v, neighbors in enumerate(graph.neighbors()):
        if len(neighbors) == 1:
            cycle = tuple(range(next_vertex, next_vertex + cycle_length))
            edges.extend(zip(cycle, (*cycle[1:], cycle[0])))
            edges.append((v, cycle[0]))
            next_vertex += cycle_length
    return Graph(next_vertex, tuple(edges))


def ported_grid(side):
    """Replace every grid vertex by a four-cycle with directional ports."""
    edges = []
    for row in range(side):
        for col in range(side):
            base = 4 * (row * side + col)
            edges.extend((base + i, base + (i + 1) % 4) for i in range(4))
            if row + 1 < side:
                edges.append((base + 2, base + 4 * side))
            if col + 1 < side:
                edges.append((base + 1, base + 7))
    return Graph(4 * side * side, tuple(edges))
