"""Propagate exact scalar thresholds through a path of ordered interfaces."""

from dataclasses import dataclass
from fractions import Fraction as F

from joint_ports import Window, at_ports, meet, nonempty, transported
from chord_windows import remote_choices, solve


@dataclass(frozen=True)
class PortRelation:
    anchors: tuple
    ports: tuple
    singles: tuple
    order: int | None
    b_axis: tuple = (F(0), F(1))
    c_axis: tuple = (F(0), F(1))

    def local(self, external):
        return tuple(meet(w, transported(v, -F(o)/s, F(1)/s))
                     for w, v, (o, s) in zip(self.ports, external, (self.b_axis, self.c_axis)))

    def project_out(self, incoming, outgoing):
        projected = remote_choices(*self.anchors, *self.local((incoming, outgoing)),
                                   *self.singles, self.order, "c")
        return {transported(w, *self.c_axis) for w in projected}

    def points(self, incoming, outgoing):
        witness = solve(*self.anchors, *self.local((incoming, outgoing)), *self.singles, self.order)
        if witness is None:
            return None
        b, c = (o+s*t for (o, s), t in zip((self.b_axis, self.c_axis), witness[2:]))
        return (b, c), witness


@dataclass(frozen=True)
class Seam:
    prefix: Window
    successor: Window
    order: int | None   # +1 means prefix < successor

    def transfer(self, intervals):
        if not intervals:
            return None
        if self.order is None:
            return self.successor
        if self.order == 1:
            lowers = [w.lower for w in intervals]
            return self.successor if None in lowers else meet(self.successor, Window(lower=min(lowers)))
        uppers = [w.upper for w in intervals]
        return self.successor if None in uppers else meet(self.successor, Window(upper=max(uppers)))

    def allowed_prefix(self, successor_value):
        if not self.successor.contains(successor_value):
            return None
        if self.order is None:
            return self.prefix
        bound = Window(upper=successor_value) if self.order == 1 else Window(lower=successor_value)
        return meet(bound, self.prefix)


def forward(relations, interfaces, first=Window()):
    """Return the allowed input windows for each patch by a left-to-right sweep."""
    if len(relations) != len(interfaces)+1:
        raise ValueError("a path of n patches needs n-1 seams")
    history = [(first,)]
    for patch, orientations in zip(relations, interfaces):
        if len(orientations) > 2:
            raise ValueError("expected at most two orientations of each split")
        state = {}
        for seam in orientations:
            projected = {w for incoming in history[-1]
                         for w in patch.project_out(incoming, seam.prefix)}
            message = seam.transfer(projected)
            if message is not None and nonempty(message):
                state[message] = None
        history.append(tuple(state))
    return history


def reconstruct(relations, interfaces, history, last=Window()):
    """Reconstruct exact anchors and ports using the stored scalar messages."""
    final = None
    for incoming in history[-1]:
        final = relations[-1].points(incoming, last)
        if final is not None:
            break
    if final is None:
        return None
    placements = [final]
    for patch, orientations, state in reversed(list(zip(relations, interfaces, history))):
        next_input = placements[-1][0][0]
        prev = None
        for seam in orientations:
            permitted = seam.allowed_prefix(next_input)
            if permitted is None:
                continue
            for incoming in state:
                prev = patch.points(incoming, permitted)
                if prev is not None:
                    break
            if prev is not None:
                break
        if prev is None:
            raise ArithmeticError("the path message has no witness")
        placements.append(prev)
    return tuple(reversed(placements))


def parabolic_control():
    # In this normalized patch c < (3*b-1)/(4*b-1) when b>1/3.
    anchor = Window(F(1, 4), F(3, 4))
    unit = Window(F(0), F(1))
    patch = PortRelation((anchor, anchor), (unit, unit), ("common",)*2, -1)
    seam = (Seam(unit, unit, -1),)
    sizes = []
    for n in (1, 2, 8, 32, 64):
        chain = (patch,)*n
        interfaces = (seam,)*(n-1)
        history = forward(chain, interfaces, Window(upper=F(3, 4)))
        end = [w for state in history[-1] for w in patch.project_out(state, Window())]
        threshold = F(1, 2)+F(1, 4*(n+1))
        endpoint = max(w.upper for w in end)
        if endpoint != threshold:
            raise ArithmeticError("wrong parabolic threshold")
        goal = threshold-F(1, 8*(n+1)**2)
        if any(patch.project_out(state, Window(lower=threshold)) for state in history[-1]):
            raise ArithmeticError("the strict boundary was reversed")
        if n <= 2 and reconstruct(chain, interfaces, history, Window(lower=goal)) is None:
            raise ArithmeticError("the generic backtrack lost a short witness")
        # Compact explicit witnesses avoid repeatedly feeding rational midpoints
        # into one another. T'(b)<=1 for b>1/2, and the slack grows by 2*delta.
        delta = F(1, 128*(n+1)**3)
        cap = F(3, 4)
        largest = 0
        for i in range(1, n+1):
            b = F(1, 2)+F(1, 4*i) - (2*i-1)*delta
            c = F(1, 2)+F(1, 4*(i+1)) - 2*i*delta
            witness = at_ports(anchor, anchor, b, c, *patch.singles, -1)
            if not F(1, 2) < b < cap or not unit.contains(c) or witness is None:
                raise ArithmeticError("an explicit parabolic witness does not verify")
            largest = max(largest, *(max(x.numerator.bit_length(), x.denominator.bit_length())
                                     for x in witness))
            cap = c
        if not goal < cap < threshold:
            raise ArithmeticError("the explicit witness missed the terminal interval")
        sizes.append({"patches": n, "max_input_windows": max(map(len, history)),
                      "upper_endpoint": str(endpoint), "strict_cut_at_endpoint_feasible": False,
                      "max_coordinate_bits_explicit_witness": largest})
    return sizes
