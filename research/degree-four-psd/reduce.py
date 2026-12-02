"""Reduce zero-edge rank-three Gram completion to connected 4-regular graphs."""

import argparse
from itertools import combinations
import json
from pathlib import Path


class Graph:
    def __init__(self, count=0, edges=()):
        if type(count) is not int or count < 0:
            raise ValueError("vertices must be a nonnegative integer")
        self.adj = [set() for _ in range(count)]
        for a, b in edges:
            self.edge(a, b)

    def fresh(self):
        vertex = len(self.adj)
        self.adj.append(set())
        return vertex

    def edge(self, a, b):
        if (type(a) is not int or type(b) is not int
                or not 0 <= a < len(self.adj) or not 0 <= b < len(self.adj)
                or a == b):
            raise ValueError(f"invalid edge: {(a, b)}")
        self.adj[a].add(b)
        self.adj[b].add(a)

    def edges(self):
        return [(a, b) for a, neighbors in enumerate(self.adj)
                for b in sorted(neighbors) if a < b]

    def components(self):
        seen = set()
        for root in range(len(self.adj)):
            if root in seen:
                continue
            stack = [root]
            seen.add(root)
            component = []
            while stack:
                vertex = stack.pop()
                component.append(vertex)
                new = self.adj[vertex] - seen
                stack.extend(new)
                seen.update(new)
            yield component

    def as_json(self):
        return {"vertices": len(self.adj), "edges": self.edges()}


def connected_copy(graph):
    output = Graph(len(graph.adj), graph.edges())
    hub = output.fresh()
    arms = []
    for component in graph.components():
        representative = component[0]
        middle = output.fresh()
        output.edge(hub, middle)
        output.edge(middle, representative)
        arms.append((middle, representative))
    return output, hub, arms


def split_ports(graph):
    output = Graph()
    ports = {}
    blocks = []
    for vertex, neighbors in enumerate(graph.adj):
        left = output.fresh()
        for neighbor in sorted(neighbors):
            right, port, a, b = (output.fresh() for _ in range(4))
            output.edge(a, b)
            for terminal in (left, right, port):
                output.edge(a, terminal)
                output.edge(b, terminal)
            blocks.append((vertex, (left, right, port), a, b))
            ports[vertex, neighbor] = port
            left = right
    for a, b in graph.edges():
        output.edge(ports[a, b], ports[b, a])
    return output, blocks


def octahedron(graph, remove_attachment_edge=False):
    parts = [tuple(graph.fresh() for _ in range(2)) for _ in range(3)]
    excluded = (parts[0][0], parts[1][0])
    for left, right in combinations(parts, 2):
        for a in left:
            for b in right:
                if not remove_attachment_edge or (a, b) != excluded:
                    graph.edge(a, b)
    return parts


def regularize(graph):
    output = Graph(len(graph.adj), graph.edges())
    if any(len(neighbors) > 4 for neighbors in graph.adj):
        raise ValueError("regularization expects maximum degree at most four")
    slots = [vertex for vertex, neighbors in enumerate(graph.adj)
             for _ in range(4 - len(neighbors))]
    fillers = []
    for u, v in zip(slots[::2], slots[1::2], strict=True):
        parts = octahedron(output, remove_attachment_edge=True)
        output.edge(u, parts[0][0])
        output.edge(v, parts[1][0])
        fillers.append((u, v, parts))
    return output, fillers


def reduce(graph):
    if not graph.adj:
        output = Graph()
        octahedron(output)
        return output
    connected, _, _ = connected_copy(graph)
    split, _ = split_ports(connected)
    regular, _ = regularize(split)
    return regular


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON with vertices and edges")
    args = parser.parse_args()
    try:
        data = json.loads(args.input.read_text())
        graph = reduce(Graph(data["vertices"], data["edges"]))
    except (OSError, TypeError, KeyError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(graph.as_json(), separators=(",", ":")))


if __name__ == "__main__":
    main()
