"""A graphic-matroid certificate for the generic dimension of a port response."""

from collections import deque
from dataclasses import dataclass


class Components:
    def __init__(self, count, edges=()):
        self.parent = list(range(count))
        self.size = [1] * count
        self.count = count
        for u, v in edges:
            self.join(u, v)

    def copy(self):
        result = Components(0)
        result.parent = self.parent.copy()
        result.size = self.size.copy()
        result.count = self.count
        return result

    def root(self, vertex):
        while self.parent[vertex] != vertex:
            self.parent[vertex] = self.parent[self.parent[vertex]]
            vertex = self.parent[vertex]
        return vertex

    def join(self, u, v):
        a, b = self.root(u), self.root(v)
        if a == b:
            return False
        if self.size[a] < self.size[b]:
            a, b = b, a
        self.parent[b] = a
        self.size[a] += self.size[b]
        self.count -= 1
        return True


@dataclass(frozen=True)
class RankCertificate:
    rank: int
    forest: tuple[int, ...]
    shared_independent_edges: tuple[int, ...]
    cut_side: tuple[int, ...]


def _augment(ground_set, first, second, chosen):
    excluded = tuple(i for i in ground_set if i not in chosen)
    inside = tuple(sorted(chosen))
    whole = {i: chosen | {i} for i in excluded}
    goals = {i for i in excluded if second(whole[i])}
    parent = {i: None for i in excluded if first(whole[i])}
    pending = deque(parent)
    while pending:
        x = pending.popleft()
        if x in goals:
            step = x
            while step is not None:
                chosen.symmetric_difference_update({step})
                step = parent[step]
            return None
        if x in chosen:
            next_steps = (y for y in excluded if y not in parent and first(whole[y] - {x}))
        else:
            next_steps = (y for y in inside if y not in parent and second(whole[x] - {y}))
        for y in next_steps:
            parent[y] = x
            pending.append(y)
    return frozenset(parent)


def generic_port_rank(order, base_edges, edited_edges, ports, *, root=0):
    """Return the generic rank of E_ports^T K^-1 B_edited.

    The input includes the fixed ground vertex. Each base edge, including a
    shunt to ground, has its own independent positive conductance parameter.
    The certificate lists base edge IDs forming a common spanning forest in
    the quotients by edited edges and port-to-ground edges. Its cut_side is
    the matching optimal edge partition for the upper bound.
    """
    base = tuple(base_edges)
    edited = tuple(edited_edges)
    port_edges = tuple((root, port) for port in ports)
    if (order < 1 or not 0 <= root < order
            or any(not (0 <= u < order and 0 <= v < order) or u == v
                   for u, v in (*base, *edited, *port_edges))):
        raise ValueError("invalid endpoints or reference node")
    if Components(order, base).count != 1:
        raise ValueError("the base graph must be connected to the ground vertex")

    def independent(contraction, edges):
        state = contraction.copy()
        return all(state.join(*base[i]) for i in edges)

    by_edits = Components(order, edited)
    by_ports = Components(order, port_edges)
    ground_set = range(len(base))
    first = lambda chosen: independent(by_edits, chosen)
    second = lambda chosen: independent(by_ports, chosen)
    shared = set()
    while True:
        reachable = _augment(ground_set, first, second, shared)
        if reachable is not None:
            break

    def extend(contraction):
        copy = contraction.copy()
        basis = set(shared)
        for i in sorted(shared):
            copy.join(*base[i])
        for i, edge in enumerate(base):
            if copy.join(*edge):
                basis.add(i)
        return basis

    forest = tuple(sorted(extend(by_edits) | extend(by_ports)))
    cut_side = tuple(i for i in ground_set if i not in reachable)
    return RankCertificate(order - 1 - len(forest), forest, tuple(sorted(shared)), cut_side)
