from collections import Counter, defaultdict, deque
from dataclasses import dataclass, replace
from itertools import product

from research.exact_one import ExactOne


# Indices refer to the four vertices on each side of the clause graph.
CLAUSE_EDGES = ((1, 1), (2, 2), (0, 2), (3, 0), (0, 1), (1, 0), (2, 3), (3, 2))
CLAUSE_COLORINGS = (
    (1, 1, 2, 2, 3, 3, 3, 3),
    (3, 1, 3, 3, 1, 2, 3, 2),
    (1, 2, 1, 2, 3, 3, 3, 3),
)
CLAUSE_BOUNDARY_PINS = ((0, 1), (1, 2), (3, 2))


@dataclass(frozen=True)
class Graph:
    order: int
    edges: tuple[tuple[int, int, int], ...]
    variable_edges: tuple[int, ...]
    witness: tuple[int, ...] | None


class GraphBuilder:
    def __init__(self):
        self.vertex_counts = [0, 0]
        self.edges = []
        self.colors = []
        self.wire_pins = defaultdict(list)

    def vertex(self, side):
        index = self.vertex_counts[side]
        self.vertex_counts[side] += 1
        return side, index

    def edge(self, start, end, *, pin=0, color=0):
        if start[0] == end[0]:
            raise ValueError("graph edge must join opposite sides")
        left, right = (start, end) if start[0] == 0 else (end, start)
        index = len(self.edges)
        self.edges.append((left[1], right[1], pin))
        self.colors.append(pin or color)
        return index

    def wire(self, start, end, first, second, truth, *, internal_pairs=1):
        a, b = (first, second) if truth else (second, first)
        pin = 6 - first - second
        index = len(self.edges)
        tail = start
        for _ in range(internal_pairs):
            near = self.vertex(end[0])
            far = self.vertex(start[0])
            left, right = (near, far) if near[0] == 0 else (far, near)
            self.wire_pins[pin].append((left, right))
            self.edge(tail, near, color=a)
            self.edge(near, far, color=b)
            tail = far
        self.edge(tail, end, color=a)
        return index

    def clause(self, side, true_port):
        inputs = [self.vertex(side) for _ in range(4)]
        other_side = [self.vertex(1 - side) for _ in range(4)]
        for (left, right), color in zip(CLAUSE_EDGES, CLAUSE_COLORINGS[true_port]):
            self.edge(inputs[left], other_side[right], color=color)
        self.edge(inputs[3], other_side[3], pin=1)
        return inputs[:3], other_side

    def close_wire_pins(self, *, offset=1, pairs_per_path=None):
        for color, pairs in self.wire_pins.items():
            group_size = len(pairs) if pairs_per_path is None else pairs_per_path
            if group_size < 2 or len(pairs) % group_size:
                raise ValueError("closing wire pins requires complete groups of at least two pairs")
            for start in range(0, len(pairs), group_size):
                group = pairs[start : start + group_size]
                for index, (left, _) in enumerate(group):
                    self.edge(left, group[(index + offset) % group_size][1], pin=color)


def build_graph(formula: ExactOne):
    """Each completion of the precolored cubic graph represents one assignment."""
    occurrences = Counter(var for clause in formula.clauses for var in clause)
    if (
        not formula.clauses
        or any(len(clause) != 3 for clause in formula.clauses)
        or occurrences.keys() != set(range(formula.variable_count))
    ):
        raise ValueError("expected a nonempty exact-one instance with all variables used")
    witness = formula.witness
    if witness is not None and (
        len(witness) != formula.variable_count
        or any(type(bit) is not bool for bit in witness)
        or any(sum(witness[var] for var in clause) != 1 for clause in formula.clauses)
    ):
        raise ValueError("reference must satisfy every exact-one triple")

    graph = GraphBuilder()
    hubs = []
    for var in range(formula.variable_count):
        count = occurrences[var]
        pairs = [(graph.vertex(0), graph.vertex(1)) for _ in range(count)]
        hubs.append(pairs)
        truth = witness[var] if witness is not None else False
        for index, (left, right) in enumerate(pairs):
            graph.wire(left, right, 2, 3, truth)
            graph.wire(right, pairs[(index + 1) % count][0], 3, 1, truth)

    used = [0] * formula.variable_count
    variable_edges = [0] * formula.variable_count
    for clause in formula.clauses:
        true_port = next(i for i, var in enumerate(clause) if witness[var]) if witness is not None else 0
        left_ports, right_side = graph.clause(0, true_port)
        right_ports, left_side = graph.clause(1, true_port)
        for vertex, pin in CLAUSE_BOUNDARY_PINS:
            graph.edge(left_side[vertex], right_side[vertex], pin=pin)
        for port, var in enumerate(clause):
            occurrence = used[var]
            left, right = hubs[var][occurrence]
            truth = witness[var] if witness is not None else False
            index = graph.wire(left, right_ports[port], 1, 2, truth)
            graph.wire(right, left_ports[port], 1, 2, truth)
            if occurrence == 0:
                variable_edges[var] = index
            used[var] += 1

    graph.close_wire_pins()
    return Graph(
        order=graph.vertex_counts[0],
        edges=tuple(graph.edges),
        variable_edges=tuple(variable_edges),
        witness=tuple(graph.colors) if witness is not None else None,
    )


def edge_domains(graph):
    """Colors available at both endpoints of each uncolored edge."""
    left = [{1, 2, 3} for _ in range(graph.order)]
    right = [{1, 2, 3} for _ in range(graph.order)]
    for row, col, pin in graph.edges:
        if pin:
            left[row].remove(pin)
            right[col].remove(pin)
    return {
        index: left[row] & right[col]
        for index, (row, col, pin) in enumerate(graph.edges) if not pin
    }


def fill_clause_singles(graph):
    """Precolor the already forced edge in each clause copy."""
    forced = {index: next(iter(colors)) for index, colors in edge_domains(graph).items() if len(colors) == 1}
    return replace(graph, edges=tuple(
        (row, col, forced.get(index, pin)) for index, (row, col, pin) in enumerate(graph.edges)
    ))


def stretch_two_candidate_edges(graph, *, min_units):
    """Increase the girth of the uncolored graph while preserving its colorings."""
    if type(min_units) is not int or min_units < 1:
        raise ValueError("expected a positive minimum unit count")
    graph = fill_clause_singles(graph)
    domains = edge_domains(graph)
    if any(len(colors) not in (2, 3) for colors in domains.values()):
        raise ValueError("expected only two- and three-candidate uncolored edges")
    ternary = [graph.edges[index] for index, colors in domains.items() if len(colors) == 3]
    if any(len({edge[side] for edge in ternary}) != len(ternary) for side in (0, 1)):
        raise ValueError("the three-candidate edges must form a matching")

    pairs = max(3, (min_units + 1) // 2)
    expanded = GraphBuilder()
    expanded.vertex_counts = [graph.order, graph.order]
    mapped = []
    for index, (row, col, pin) in enumerate(graph.edges):
        start, end = (0, row), (1, col)
        color = graph.witness[index] if graph.witness is not None else 0
        if pin or len(domains[index]) == 3:
            mapped.append(expanded.edge(start, end, pin=pin, color=color))
        else:
            first, second = sorted(domains[index])
            mapped.append(expanded.wire(start, end, first, second, color == first, internal_pairs=pairs))

    # Within each path, left vertex i meets right vertices i and i+1. Pin to i-1.
    expanded.close_wire_pins(offset=-1, pairs_per_path=pairs)
    return Graph(
        order=expanded.vertex_counts[0],
        edges=tuple(expanded.edges),
        variable_edges=tuple(mapped[index] for index in graph.variable_edges),
        witness=tuple(expanded.colors) if graph.witness is not None else None,
    )


def perfect_matching(adjacency):
    """Find a perfect matching in a regular bipartite graph by augmenting paths."""
    n = len(adjacency)
    left_match = [-1] * n
    right_match = [-1] * n
    for root in range(n):
        visited_cols = {}
        pending = deque([root])
        free = -1
        while pending and free < 0:
            row = pending.popleft()
            for col in sorted(adjacency[row]):
                if col in visited_cols:
                    continue
                visited_cols[col] = row
                if right_match[col] < 0:
                    free = col
                    break
                pending.append(right_match[col])
        if free < 0:
            raise ValueError("expected a perfect matching in the complement")
        while free >= 0:
            row = visited_cols[free]
            prior = left_match[row]
            left_match[row] = free
            right_match[free] = row
            free = prior
    return left_match


def latin_square(graph, *, use_witness=False):
    """Embed precolored edges as symbols 1–3 and pin all other symbols."""
    n = graph.order
    grid = [0] * (n * n)
    remaining = [set(range(n)) for _ in range(n)]
    if use_witness and graph.witness is None:
        raise ValueError("graph does not contain a witness coloring")
    for index, (row, col, pin) in enumerate(graph.edges):
        grid[row * n + col] = graph.witness[index] if use_witness else pin
        remaining[row].remove(col)
    for symbol in range(4, n + 1):
        for row, col in enumerate(perfect_matching(remaining)):
            grid[row * n + col] = symbol
            remaining[row].remove(col)
    return tuple(grid)


def count_width_two(sudoku, puzzle):
    """Count completions after singles when every remaining cell is bivalue."""
    state = sudoku.propagate(puzzle)
    if state is None:
        return 0
    _, candidates = state
    if any(options.bit_count() > 2 for options in candidates.values()):
        return None

    placement_edges = defaultdict(set)
    by_unit_digit = defaultdict(list)

    def opposite(first, second):
        placement_edges[first].add(second)
        placement_edges[second].add(first)

    for cell, options in candidates.items():
        low = options & -options
        high = options ^ low
        opposite((cell, low), (cell, high))
        for unit in sudoku.cell_units[cell]:
            by_unit_digit[unit, low].append((cell, low))
            by_unit_digit[unit, high].append((cell, high))
    for left, right in by_unit_digit.values():
        opposite(left, right)

    labels = {}
    components = 0
    for placement in placement_edges:
        if placement in labels:
            continue
        components += 1
        labels[placement] = False
        pending = [placement]
        while pending:
            current = pending.pop()
            expected = not labels[current]
            for neighbor in placement_edges[current]:
                if neighbor in labels:
                    if labels[neighbor] != expected:
                        return 0
                else:
                    labels[neighbor] = expected
                    pending.append(neighbor)
    return 2 ** components


def count_width_three(sudoku, puzzle):
    """Branch only on ternary cells, then count each binary residual exactly."""
    state = sudoku.propagate(puzzle)
    if state is None:
        return 0
    board, candidates = state
    if any(options.bit_count() > 3 for options in candidates.values()):
        return None
    ternary_cells = [cell for cell, options in candidates.items() if options.bit_count() == 3]
    choices = [
        [digit for digit in range(1, sudoku.side + 1) if candidates[cell] & (1 << (digit - 1))]
        for cell in ternary_cells
    ]
    total = 0
    for digits in product(*choices):
        branch = list(board)
        for cell, digit in zip(ternary_cells, digits):
            branch[cell] = digit
        total += count_width_two(sudoku, branch)
    return total
