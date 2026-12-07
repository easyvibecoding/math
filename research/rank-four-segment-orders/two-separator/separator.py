"""Exact four-state gluing, with a finite solver for bags of at most five lines."""

from functools import cache
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

STATES = frozenset(product((-1, 1), repeat=2))
CATALOGUE = run_path(str(Path(__file__).resolve().parents[1] / "five_lines.py"))


def components(vertices, edges):
    neighbours = {v: set() for v in vertices}
    for u, v in edges:
        if u in neighbours and v in neighbours:
            neighbours[u].add(v)
            neighbours[v].add(u)
    unseen = set(vertices)
    result = []
    while unseen:
        v = min(unseen)
        undiscovered = [v]
        unseen.remove(v)
        group = {v}
        while undiscovered:
            for w in sorted(neighbours[undiscovered.pop()] & unseen):
                unseen.remove(w)
                group.add(w)
                undiscovered.append(w)
        result.append(frozenset(group))
    return result


def edge(u, v):
    if u == v:
        raise ValueError("a probe must have two distinct endpoints")
    return tuple(sorted((u, v)))


def split_block(vertices, edges):
    """Build a tree of bags from one biconnected block or one bridge.

    Added structural edges are not constraints. For a general carrier call
    this on each block. The search for cutting pairs is deliberately simple.
    """
    vertices, edges = frozenset(vertices), frozenset(edges)
    if not vertices or any(len(e) != 2 or e[0] >= e[1] or not set(e) <= vertices
                           for e in edges):
        raise ValueError("invalid block graph")
    if len(components(vertices, edges)) != 1 or any(
            len(components(vertices - {v}, edges)) > 1 for v in vertices):
        raise ValueError("split_block requires a connected block without a cut vertex")
    bags, tree = [], []

    def descend(part, structural):
        for poles in combinations(sorted(part), 2):
            removed = frozenset(poles)
            parts = components(part - removed, structural)
            if len(parts) < 2:
                continue
            sides = (parts[0] | removed, frozenset.union(*parts[1:]) | removed)
            left, right = [
                descend(side, {e for e in structural if set(e) <= side} | {poles})
                for side in sides
            ]
            a = next(i for i in left if removed <= bags[i])
            b = next(i for i in right if removed <= bags[i])
            tree.append((a, b))
            return left + right
        i = len(bags)
        bags.append(part)
        return [i]

    descend(vertices, edges)
    return bags, tree


@cache
def orders(size):
    """Certify the finite catalogue: sweep upper bound = rational lower bound."""
    fixed = CATALOGUE["rational_catalogue"](size)
    admissible, _ = CATALOGUE["wiring_orders"](size)
    if set(fixed) != admissible:
        raise AssertionError("wiring completeness has not been matched by rational layouts")
    return tuple(CATALOGUE["labelled_catalogue"](fixed))


def solve_bag(vertices, constraints):
    """Feasibility over all orientations and gaps in all exact small layouts."""
    vertices = tuple(sorted(vertices))
    if len(vertices) > 5:
        raise ValueError("prototype only certifies bags on at most five lines")
    if any(not allowed for allowed in constraints.values()):
        return False
    if len(vertices) <= 1:
        return True
    local = {u: i for i, u in enumerate(vertices)}
    rules = {(local[u], local[v]): allowed for (u, v), allowed in constraints.items()}
    for order in orders(len(vertices)):
        domains = []
        for i, row in enumerate(order):
            sets = {frozenset(s) for gap in range(len(row) + 1)
                    for s in (row[:gap], row[gap:])}
            domains.append([
                choices for choices in sets if all(
                    any((1 if j in choices else -1) == state[slot] for state in allowed)
                    for (u, v), allowed in rules.items()
                    for slot, a, j in ((0, u, v), (1, v, u)) if a == i)
            ])
        if not all(domains):
            continue
        assignment = {}
        schedule = sorted(range(len(vertices)), key=lambda i: len(domains[i]))

        def extend(step):
            if step == len(schedule):
                return True
            i = schedule[step]
            for mask in domains[i]:
                assignment[i] = mask
                if all((1 if v in assignment[u] else -1,
                        1 if u in assignment[v] else -1) in allowed
                       for (u, v), allowed in rules.items()
                       if u in assignment and v in assignment):
                    if extend(step + 1):
                        return True
            assignment.pop(i, None)
            return False

        if extend(0):
            return True
    return False


def intersect_rule(rules, pair, allowed):
    rules[pair] = rules.get(pair, STATES) & allowed


def solve_tree(bags, tree, constraints, root=0):
    """Return exact feasibility with outgoing tables recorded during the run.

    Tree and pair-coverage checks are mandatory. Contacts not in a separator
    are stored exactly once; outgoing tests do not add contacts.
    """
    bags = [frozenset(bag) for bag in bags]
    tree = list(tree)
    if not bags or any(not bag for bag in bags) or not 0 <= root < len(bags):
        raise ValueError("invalid bags or root")
    neighbours = {i: set() for i in range(len(bags))}
    for i, j in tree:
        if i not in neighbours or j not in neighbours or i == j or j in neighbours[i]:
            raise ValueError("invalid tree edge")
        if len(bags[i] & bags[j]) > 2:
            raise ValueError("separator exceeds two lines")
        neighbours[i].add(j)
        neighbours[j].add(i)
    if len(tree) != len(bags) - 1:
        raise ValueError("bags must form a tree")
    parent, visit = {root: None}, [root]
    for i in visit:
        for j in sorted(neighbours[i] - parent.keys()):
            parent[j] = i
            visit.append(j)
    if len(visit) != len(bags):
        raise ValueError("disconnected bag tree")
    occurrences = {}
    for i, bag in enumerate(bags):
        for v in bag:
            occurrences.setdefault(v, set()).add(i)
    for containing in occurrences.values():
        if sum(len(neighbours[i] & containing) for i in containing) != 2 * (
                len(containing) - 1):
            raise ValueError("running intersection fails")
    rules = [{} for _ in bags]
    for pair, allowed in constraints.items():
        if (len(pair) != 2 or pair[0] >= pair[1] or not allowed <= STATES):
            raise ValueError("invalid predicate")
        owners = occurrences.get(pair[0], set()) & occurrences.get(pair[1], set())
        if not owners:
            raise ValueError("uncovered predicate")
        # Put a real shared constraint in one bag. Four-state propagation
        # communicates its restriction to every other relevant bag.
        rules[min(owners)][pair] = allowed

    tables = {}
    for i in reversed(visit):
        if i == root:
            return solve_bag(bags[i], rules[i]), tables
        p = parent[i]
        poles = tuple(sorted(bags[i] & bags[p]))
        if len(poles) < 2:
            tables[i] = solve_bag(bags[i], rules[i])
            if not tables[i]:
                return False, tables
            continue
        allowed = set()
        for state in sorted(rules[i].get(poles, STATES)):
            restricted = dict(rules[i])
            restricted[poles] = frozenset({state})
            if solve_bag(bags[i], restricted):
                allowed.add(state)
        tables[i] = frozenset(allowed)
        intersect_rule(rules[p], poles, tables[i])
    raise AssertionError("root was not processed")


def labels(blocks):
    """Translate oriented negative/positive blocks into allowed states."""
    signs = {(u, v): s for u, (before, after) in blocks.items()
             for s, side in ((-1, before), (1, after)) for v in side}
    return {e: frozenset((i, j) for i, j in STATES
                         if i == signs.get(e, i) and j == signs.get(e[::-1], j))
            for e in {edge(*p) for p in signs}}


def from_lines(edges):
    """An exact rational 2+2 prescription for every degree-four vertex.

    Supported lines are y=i*x+i*i, with crossing x=-(i+j).
    """
    edges = sorted(edges)
    neighbours = {}
    for u, v in edges:
        neighbours.setdefault(u, []).append(v)
        neighbours.setdefault(v, []).append(u)
    blocks = {}
    for u, others in neighbours.items():
        row = sorted(others, reverse=True)
        mid = len(row) // 2
        blocks[u] = row[:mid], row[mid:]
    return labels(blocks)
