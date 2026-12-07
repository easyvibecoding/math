"""Exact replay of the two-port and path controls."""

import json
import random
from fractions import Fraction as F

from joint_ports import Curve, Strip, Window, at_ports, compose, positive_quadratic, strips
from controls import port_dependence
from marked_fixture import literal_json
from marked_cycle import check_cycle
from marked_path import marked_probe
from overlap import FIRST_THREE, assemble, marginal_order
from path_states import PortRelation, Seam, forward, parabolic_control, reconstruct
from verify import require


def membership_controls():
    rng = random.Random(2026120622)
    grid = [F(i, 6) for i in range(-10, 15)]
    singles = (None, "common", "remote", "mutual")
    checked = exceptions = inside = 0
    for _ in range(70):
        windows = tuple(Window(*sorted(rng.sample(grid, 2))) for _ in range(4))
        args = (rng.choice(singles), rng.choice(singles), rng.choice((None, -1, 1)))
        pieces = strips(*windows, *args)
        A, D, B, C = windows
        for _ in range(12):
            b, c = (lo+(hi-lo)*F(rng.randrange(1, 18), 18)
                    for lo, hi in ((B.lower, B.upper), (C.lower, C.upper)))
            exact = at_ports(A, D, b, c, *args)
            got = any(s.horizontal.contains(b) and s.at(b).contains(c) for s in pieces)
            if exact is not None and not got and (b == 1-c or any(
                    b in (s.horizontal.lower, s.horizontal.upper) for s in pieces)):
                exceptions += 1
                continue
            require(got == (exact is not None), "joint strip disagrees with fixed-coordinate feasibility")
            checked += 1
            inside += got
    require(at_ports(Window(0, 1), Window(0, 1), F(1, 2), F(1, 2), None, None, -1)
            is not None, "the exceptional m=1 chart should be handled by fixed-port recovery")
    return {"seed": 2026120622, "decisions": checked, "feasible": inside,
            "exceptional_checks_set_aside": exceptions, "explicit_m_equal_one_control": True}


def quadratic_control():
    domain = Window(F(1, 2), F(2))
    left = (Strip(domain, Curve((1, 0), (0, 1)), None),)
    tangent = (Strip(domain, None, Curve((2, -1))),)
    raised = (Strip(domain, None, Curve((F(33, 16), -1))),)
    deltas = (marginal_order(left, tangent, 0, 1), marginal_order(left, tangent, 1, 1))
    require(all(deltas) and compose(left, tangent, 1, 1) is None,
            "a tangent should satisfy neither strict comparison simultaneously")
    winner = compose(left, raised, 1, 1)
    require(winner is not None and positive_quadratic((-2, 0, 1), Window(1, F(3, 2))) is not None,
            "lost a positive quadratic chamber")
    require(positive_quadratic((0, 0, 1), Window(-1, 1)) is not None and
            positive_quadratic((0, 0, -1), Window(-1, 1)) is None,
            "strict even-multiplicity root was classified incorrectly")
    return {"marginals_pass_at_tangency": True, "joint_feasible_at_tangency": False,
            "raised_witness": [[str(x) for x in row] for row in winner]}


def two_states():
    anchors = Window(F(1, 4), F(3, 4))
    unit = Window(F(0), F(1))
    relation = PortRelation((anchors, anchors), (unit, unit), ("common",)*2, -1)
    modes = (Seam(Window(upper=F(1, 2)), Window(F(7, 10), F(4, 5)), 1),
             Seam(Window(lower=F(1, 2)), Window(F(2, 5), F(1, 2)), -1))
    chain = (relation, relation)
    states = forward(chain, (modes,), Window(upper=F(3, 4)))
    require(len(states[1]) == 2, "an alternative input window was lost")
    goal = Window(lower=F(3, 5))
    witness = reconstruct(chain, (modes,), states, goal)
    require(witness is not None and modes[0].successor.contains(witness[1][0][0]),
            "the only successful orientation was discarded")
    rejected = forward(chain, ((modes[1],),), Window(upper=F(3, 4)))
    require(reconstruct(chain, ((modes[1],),), rejected, goal) is None,
            "the blocked orientation should have no witness")
    return {"max_input_windows": 2, "single_orientation_at_goal_feasible": False,
            "two_orientations_at_goal_feasible": True}


def midpoint_control():
    anchors = Window(F(1, 4), F(3, 4))
    unit = Window(F(0), F(1))
    patch = PortRelation((anchors, anchors), (unit, unit), ("common",)*2, -1)
    results = {}
    for n in (1, 2, 4, 6):
        chain = (patch,)*n
        modes = ((Seam(unit, unit, -1),),)*(n-1)
        history = forward(chain, modes, Window(upper=F(3, 4)))
        goal = F(1, 2)+F(1, 4*(n+1))-F(1, 8*(n+1)**2)
        witness = reconstruct(chain, modes, history, Window(lower=goal))
        require(witness is not None, "missing generic midpoint witness")
        results[str(n)] = max(max(x.numerator.bit_length(), x.denominator.bit_length())
                              for _, parameters in witness for x in parameters)
    return results


def main():
    base = {**FIRST_THREE, "W": (3, 2, -6)}
    plain = assemble(base, (0,)*8)
    require("witness" in plain, "missing unrefined two-seam positive")
    cycles = [check_cycle(n, cut) for n, cut in ((3, 0), (3, 1), (3, 2), (6, 0))]
    require(len({r["fixed_supports_sha256"] for r in cycles if r["patches"] == 3}) == 1,
            "the three reversal witnesses must use the same frozen arrangement")
    report = {"prior_negative_control": port_dependence(),
              "strip_membership": membership_controls(),
              "quadratic_tangency": quadratic_control(),
              "two_orientations": two_states(),
              "marked_path": marked_probe(),
              "parabolic_path": parabolic_control(),
              "midpoint_max_coordinate_bits": midpoint_control(),
              "marked_cycle_after_one_order_reversal": cycles,
              "unrefined_eight_support_overlap": literal_json(plain["witness"])}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
