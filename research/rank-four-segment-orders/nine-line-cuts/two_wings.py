"""Check both degree-three pairs against the same five fixed supports."""

import json
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product

from nine_carrier import ADJACENCY, EDGES, FRAME, HERE, LABELS
from build_certificates import homogeneous
from controls import affine_line, contact_windows, intersection, normal_frame, pair_singles, splice
from chord_windows import Window, between, remote_choices, solve
from verify import literal_hypergraph, require, verify_intersections
from replay_nine import check


CORE = "XYZVU"
WINGS = (("QP", "VYX"), ("RS", "UYZ"))
NEGATIVE = "222110110"
POSITIVE = "212110110"


def meet(left, right):
    return Window(max((x for x in (left.lower, right.lower) if x is not None), default=None),
                  min((x for x in (left.upper, right.upper) if x is not None), default=None))


def transported(w, offset, scale):
    ends = [None if t is None else offset + scale*t for t in (w.lower, w.upper)]
    return Window(*(ends if scale > 0 else ends[::-1]))


@dataclass(frozen=True)
class Wing:
    pair: str
    chart: str
    reverse: object
    forward: object
    offset: F
    scale: F
    A: Window
    D: Window
    C: Window
    singles: tuple
    anchor_order: int | None

    def in_chart(self, w):
        return transported(w, -self.offset/self.scale, 1/self.scale)

    def available_on_y(self, w):
        projected = remote_choices(self.A, self.D, self.in_chart(w), self.C,
                                   *self.singles, self.anchor_order)
        return {transported(x, self.offset, self.scale) for x in projected}

    def install(self, fixed, window):
        windows = self.A, self.D, self.in_chart(window), self.C
        proposal = solve(*windows, *self.singles, self.anchor_order)
        require(proposal is not None, "a projected wing cannot be reinserted")
        chart_layout = {i: self.forward(line) for i, line in fixed.items()}
        after = splice(chart_layout, self.pair, self.chart, windows,
                       self.singles, self.anchor_order, proposal)
        return {**fixed, **{i: self.reverse(after[i]) for i in self.pair}}


def wing_branches(core, code, pair, chart):
    p, q = pair
    x, _, z = chart
    local, forward, reverse = normal_frame(core, chart)
    (px, py), (dx, dy) = reverse(((0, 0), (0, 1)))
    require(px == dx == 0 and dy, "the shared Y coordinate must be vertical")
    for ((A, D), order), ((C,), _) in product(
            contact_windows(local, ADJACENCY, code, x, (p, q), labels=LABELS),
            contact_windows(local, ADJACENCY, code, z, (q,), labels=LABELS)):
        yield Wing(pair, chart, reverse, forward, py, dy, A, D, C,
                   pair_singles(ADJACENCY, code, pair, chart, LABELS), order)


def separator_cut(lhs, rhs):
    def interval_key(w):
        return w.lower is not None, w.lower or 0, w.upper is None, w.upper or 0

    for first in sorted(lhs, key=interval_key):
        for second in sorted(rhs, key=interval_key):
            cut = between(first.lower, second.upper)
            if cut is not None:
                return cut
    return None


def projected_pair(core, code):
    """Decide the marked split over this fixed core and construct a positive lift."""
    require(set(core) == set(CORE) and core["Y"] == FRAME["Y"], "invalid fixed core")
    verify_intersections(core)
    fixed = {i: affine_line(line) for i, line in core.items()}
    branches = [tuple(wing_branches(fixed, code, pair, chart)) for pair, chart in WINGS]
    attempted = independent = 0
    for (left_y, right_y), order in contact_windows(
            fixed, ADJACENCY, code, "Y", ("Q", "R"), vertical=True, labels=LABELS):
        for left, right in product(*branches):
            attempted += 1
            choices = left.available_on_y(left_y), right.available_on_y(right_y)
            if not all(choices):
                continue
            independent += 1
            cut = None
            if order is not None:
                low, high = choices if order < 0 else choices[::-1]
                cut = separator_cut(low, high)
                if cut is None:
                    continue
                below, above = Window(upper=cut), Window(lower=cut)
                first, second = (below, above) if order < 0 else (above, below)
                left_y, right_y = meet(left_y, first), meet(right_y, second)
            joined = right.install(left.install(fixed, left_y), right_y)
            layout = {i: homogeneous(line) for i, line in joined.items()}
            require(all(layout[i] == core[i] for i in CORE), "a fixed support moved")
            pts, segs = literal_hypergraph(layout, EDGES, code, LABELS)
            require((len(pts), len(segs)) == (34, 18), "wrong literal lift counts")
            return {"branches": attempted, "individually_extendible_branches": independent,
                    "cut": None if cut is None else str(cut), "layout": layout}
    return {"branches": attempted, "individually_extendible_branches": independent, "layout": None}


def probe():
    core = {**FRAME, "V": (3, -9, 7), "U": (56, -70, 61)}
    positive = projected_pair(core, tuple(map(int, POSITIVE)))
    require(positive["layout"] is not None, "lost a full nine-support positive witness")
    code = tuple(map(int, NEGATIVE))
    negative = projected_pair(core, code)
    require(negative["layout"] is None and negative["individually_extendible_branches"] == 4,
            "frozen interface must block independently extendible wings")
    fixed = {i: affine_line(row) for i, row in core.items()}
    q_upper, r_lower = (intersection(fixed, "Y", i)[1] for i in "VU")
    require((q_upper, r_lower) == (F(7, 9), F(61, 70)), "incorrect frozen poles")
    # Both common endpoints are singletons. The two intersection parameters
    # must both be positive, so b/(1-c)>0. With c<1 this forces b>0 on each wing.
    [(windows, order)] = list(contact_windows(
        fixed, ADJACENCY, code, "Y", ("Q", "R"), vertical=True, labels=LABELS))
    require(order == 1, "the frozen obstruction requires R before Q")
    side_witnesses = {}
    for (pair, chart), y_window, other_bound in zip(WINGS, windows, (F(183, 392), F(1))):
        wing_list = list(wing_branches(fixed, code, pair, chart))
        require(len(wing_list) == 2, "missing an anchor orientation")
        side_witnesses[pair] = []
        for wing in wing_list:
            require(wing.singles == ("common",)*2 and wing.C.upper == other_bound <= 1
                    and wing.offset == (q_upper if pair == "QP" else r_lower)
                    and (wing.scale < 0 if pair == "QP" else wing.scale > 0),
                    "the short sign proof does not apply")
            witness = solve(wing.A, wing.D, wing.in_chart(y_window), wing.C, *wing.singles,
                            wing.anchor_order)
            require(witness is not None, "each side should extend by itself")
            standalone = wing.install(fixed, y_window)
            verify_intersections({i: homogeneous(line) for i, line in standalone.items()})
            shared_y = intersection(standalone, "Y", pair[0])[1]
            require(shared_y < q_upper if pair == "QP" else shared_y > r_lower,
                    "standalone witness contradicts the sign proof")
            side_witnesses[pair].append({"chart": chart, "parameters": list(map(str, witness)),
                                         "verified_shared_y": str(shared_y)})
    global_witness = check((HERE / "certificates.json").read_bytes(), NEGATIVE)
    return {"fixed_lines": core, "positive": {"prescription": POSITIVE, **positive},
            "frozen_obstruction": {"prescription": NEGATIVE, **negative,
                                   "q_y_upper": str(q_upper), "r_y_lower": str(r_lower),
                                   "gap": str(r_lower-q_upper),
                                   "standalone_wings": side_witnesses,
                                   "unfrozen_literal_witness": global_witness}}


if __name__ == "__main__":
    print(json.dumps(probe(), indent=2))
