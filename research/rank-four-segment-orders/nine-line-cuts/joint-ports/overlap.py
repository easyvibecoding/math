"""Two actual marked triangles sharing both fixed remote supports."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import inf

from joint_ports import Window, compose, meet, strips, transported
from build_certificates import homogeneous
from carriers import neighbors
from chord_windows import solve
from controls import affine_line, contact_windows, normal_frame, pair_singles, splice
from verify import literal_hypergraph, require, verify_intersections


LABELS = "XYZWPQRS"
PAIRS = ("PQ", "RS")
CHARTS = ("XYZ", "WYZ")
MARKS = tuple(sorted(tuple(sorted(e)) for e in
                     "XY XZ WY WZ XP XQ PQ YP ZQ WR WS RS YR ZS".split()))
ADJACENCY = neighbors(MARKS, LABELS)
FIRST_THREE = {"X": (1, 1, -1), "Y": (1, 0, 0), "Z": (0, 1, 0)}


@dataclass(frozen=True)
class Patch:
    pair: str
    chart: str
    forward: object
    reverse: object
    axes: tuple
    A: Window
    D: Window
    singleton: tuple
    anchor_order: int | None

    def local(self, windows):
        return tuple(transported(w, -o/s, 1/s) for w, (o, s) in zip(windows, self.axes))

    def world_strips(self, windows):
        (o, s), (v, t) = self.axes
        return tuple(x.on_axes(o, s, v, t) for x in
                     strips(self.A, self.D, *self.local(windows), *self.singleton, self.anchor_order))

    def install(self, core, windows):
        windows = self.A, self.D, *self.local(windows)
        proposal = solve(*windows, *self.singleton, self.anchor_order)
        require(proposal is not None, "the selected joint ports cannot be reconstructed")
        local = {i: self.forward(line) for i, line in core.items()}
        full = splice(local, self.pair, self.chart, windows, self.singleton, self.anchor_order, proposal)
        return {**core, **{i: self.reverse(full[i]) for i in self.pair}}


def framed_patch(layout, pair, chart, a, d, singles, order):
    _, forward, reverse = normal_frame(layout, chart)
    (_, y0), (_, dy) = reverse(((0, 0), (0, 1)))
    (z0, _), (dz, _) = reverse(((0, 1), (1, -1)))
    return Patch(pair, chart, forward, reverse, ((y0, dy), (z0, dz)), a, d, singles, order)


def patch_branches(layout, code, pair, chart, adjacency=ADJACENCY, labels=LABELS):
    local, forward, reverse = normal_frame(layout, chart)
    (_, y0), (_, dy) = reverse(((0, 0), (0, 1)))
    (z0, _), (dz, _) = reverse(((0, 1), (1, -1)))
    for (A, D), order in contact_windows(local, adjacency, code, chart[0], pair, labels=labels):
        yield Patch(pair, chart, forward, reverse, ((y0, dy), (z0, dz)), A, D,
                    pair_singles(adjacency, code, pair, chart, labels), order)


def interface_branches(layout, code, adjacency=ADJACENCY, labels=LABELS):
    y = contact_windows(layout, adjacency, code, "Y", "PR", vertical=True, labels=labels)
    z = contact_windows(layout, adjacency, code, "Z", "QS", labels=labels)
    for ((y1, y2), oy), ((z1, z2), oz) in product(y, z):
        yield (y1, z1), (y2, z2), None if oy is None else -oy, None if oz is None else -oz


def limits(strip, coordinate):
    if coordinate == 0:
        a, b = strip.horizontal.lower, strip.horizontal.upper
        return -inf if a is None else a, inf if b is None else b
    lower, upper = strip.lower, strip.upper
    a, b = strip.horizontal.lower, strip.horizontal.upper
    lo = -inf if lower is None else (
        lower.limit(a, 1) if lower.direction() >= 0 else lower.limit(b, -1))
    hi = inf if upper is None else (
        upper.limit(b, -1) if upper.direction() >= 0 else upper.limit(a, 1))
    return lo, hi


def marginal_order(first, second, coordinate, direction):
    if direction is None:
        return bool(first and second)
    a, b = (first, second) if direction == 1 else (second, first)
    return min((limits(x, coordinate)[0] for x in a), default=inf) < max(
        (limits(x, coordinate)[1] for x in b), default=-inf)


def joined_geometry(fixed, patches, windows, targets, code, marks=MARKS, labels=LABELS):
    (x1, y1), (x2, y2) = targets
    sides = [[], []]
    for u, v in ((x1, x2), (y1, y2)):
        cut = (u+v)/2
        lower, upper = Window(upper=cut), Window(lower=cut)
        a, b = (lower, upper) if u < v else (upper, lower)
        sides[0].append(a)
        sides[1].append(b)
    geometry = fixed
    for patch, required, cuts in zip(patches, windows, sides):
        geometry = patch.install(geometry, tuple(meet(w, cut) for w, cut in zip(required, cuts)))
    actual = {i: homogeneous(line) for i, line in geometry.items()}
    require(all(actual[i] == homogeneous(line) for i, line in fixed.items()),
            "a fixed joining support moved")
    points, segments = literal_hypergraph(actual, marks, code, labels)
    require((len(points), len(segments)) == (len(marks)+2*len(labels), 2*len(labels)),
            "unexpected literal lift")
    return actual, points, segments


def assemble(fixed, code, marks=MARKS, labels=LABELS):
    verify_intersections(fixed)
    layout = {i: affine_line(row) for i, row in fixed.items()}
    adjacency = neighbors(marks, labels)
    branches = [tuple(patch_branches(layout, code, p, chart, adjacency, labels))
                for p, chart in zip(PAIRS, CHARTS)]
    verdict = {"branches": 0, "nonempty_pairs": 0, "both_marginal_orders": 0}
    for a, b, oy, oz in interface_branches(layout, code, adjacency, labels):
        for p, q in product(*branches):
            verdict["branches"] += 1
            first, second = p.world_strips(a), q.world_strips(b)
            if not first or not second:
                continue
            verdict["nonempty_pairs"] += 1
            if not (marginal_order(first, second, 0, oy) and marginal_order(first, second, 1, oz)):
                continue
            verdict["both_marginal_orders"] += 1
            result = compose(first, second, oy, oz)
            if result is None:
                continue
            verdict["targets"] = result
            verdict["witness"] = joined_geometry(layout, (p, q), (a, b), result, code, marks, labels)
            return verdict
    return verdict
