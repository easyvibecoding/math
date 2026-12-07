"""Cyclic ordered-port obstruction and exact witnesses after cutting a comparison."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import count
import json

from joint_ports import Window, at_ports
from marked_fixture import attach_markers
from build_certificates import homogeneous
from carriers import neighbors
from controls import normal_frame, splice
from glue import at, contact, det, generic, subtract
from verify import literal_hypergraph, require, split_options, verify_intersections


def on(line, point):
    return det(subtract(point, line[0]), line[1]) == 0


def coordinates(line, start, end):
    return lambda t: at(line, start+t*(end-start))


def frozen_cycle(n, delta):
    width = max(2, len(str(2*n)))
    rails = tuple(f"L{i:0{width}}" for i in range(n))
    fixed = {i: ((0, k*k), (1, k)) for k, i in enumerate(rails, 1)}
    endpoints, at_rail, anchors = {}, {}, {}
    for j, rail in enumerate(rails):
        line = fixed[rail]
        first = contact(line, fixed[rails[j-1]])[0]
        second = contact(line, fixed[rails[(j+1) % n]])[0]
        at_rail[rail] = coordinates(line, first, second)
        endpoints[rail] = first, second
        banned = {(contact(line, fixed[k])[0]-first)/(second-first) for k in rails if k != rail}
        a = next(F(1, 4)+F(1, 64*k) for k in count(1) if F(1, 4)+F(1, 64*k) not in banned)
        b = next(F(7, 8)-F(1, 64*k) for k in count(1) if F(7, 8)-F(1, 64*k) not in banned)
        anchors[rail] = at_rail[rail](a), at_rail[rail](b)
    stems, placements = [], []
    eta = delta/8
    for i, previous in enumerate(rails):
        after = rails[(i+1) % n]
        stem = f"X{i:0{width}}"
        retained = [p for points in anchors.values() for p in points]
        for k in count(2):
            din, aout = eta/k, 1-eta/(k*k)
            p, q = at_rail[previous](din), at_rail[after](aout)
            new = (p, subtract(q, p))
            if any(on(new, x) for x in retained) or not generic([*fixed.values(), new]):
                continue
            desired = (at(new, F(1, 4)), at(new, F(3, 4)))
            if any(on(line, x) for line in fixed.values() for x in desired):
                continue
            fixed[stem] = new
            anchors[stem] = desired
            placements.append((din, aout))
            stems.append(stem)
            break
    marked = []
    marker_points = {}
    for i, key in enumerate(anchors):
        for stem, point in zip(("A", "B"), anchors[key]):
            marker = f"{stem}{i:0{width}}"
            marker_points[marker] = point
            marked.append((key, marker))
    markers = tuple(marker_points)
    marked.extend(zip(markers, markers[1:]+markers[:1]))
    frozen = attach_markers(fixed, marker_points)
    return rails, stems, endpoints, placements, frozen, marked


def check_cycle(n, cut):
    if n < 3 or not 0 <= cut < n:
        raise ValueError("need at least three patches and a cyclic seam index")
    width = max(2, len(str(2*n)))
    delta = F(1, 128*(n+1)**3)
    rails, stems, ends, affine, fixed, edges = frozen_cycle(n, delta)
    private = tuple((f"P{i:0{width}}", f"Q{i:0{width}}") for i in range(n))
    for i, (p, q) in enumerate(private):
        edges.extend(((p, q), (p, stems[i]), (q, stems[i]), (p, rails[i]), (q, rails[(i+1) % n])))
    edges = tuple(sorted(tuple(sorted(e)) for e in edges))
    anchor = Window(F(1, 4), F(3, 4))
    laid = dict(fixed)
    for j in range(1, n+1):
        i = (cut+j-1) % n
        b = F(1, 2)+F(1, 4*j)-(2*j-1)*delta
        c = F(1, 2)+F(1, 4*(j+1))-2*j*delta
        proposal = at_ports(anchor, anchor, b, c, "common", "common", -1)
        ox, oy = (Window(t-delta/16, t+delta/16) for t in (b, c))
        require(proposal is not None, "the compact path coordinates must be feasible")
        chart = stems[i], rails[i], rails[(i+1) % n]
        pair = private[i]
        local, _, reverse = normal_frame(laid, chart)
        after = splice(local, pair, chart, (anchor, anchor, ox, oy), ("common",)*2, -1, proposal)
        laid.update({v: reverse(after[v]) for v in pair})
    lines = {i: homogeneous(line) for i, line in laid.items()}
    require(all(lines[i] == homogeneous(line) for i, line in fixed.items()),
            "a fixed cycle support moved")
    labels = tuple(sorted(lines))
    crossings = verify_intersections(lines)
    adjacent = neighbors(edges, labels)
    options = split_options(lines, crossings, adjacent, labels)
    for i, rail in enumerate(rails):
        line = laid[rail]
        first, second = ends[rail]
        p, q = private[i][0], private[i-1][1]
        coord = [(contact(line, laid[v])[0]-first)/(second-first) for v in (p, q)]
        require((coord[0] < coord[1]) == (i != cut), "wrong cyclic seam order")
        require(all(F(1, 3) < t < F(4, 5) for t in coord), "a port left the two retained markers")
        lo, hi = affine[i][0], affine[i-1][1]
        require(lo < coord[0] < 1 and 0 < coord[1] < hi, "the chart left its interior")
    code = []
    for key, choices in zip(labels, options):
        if key[0] in "PQ":
            i = int(key[1:])
            digit = adjacent[key].index(stems[i])
            require(digit in choices, "a common contact lost its extreme position")
        else:
            digit = choices[0]
        code.append(digit)
    points, segments = literal_hypergraph(lines, edges, code, labels)
    raw = json.dumps({i: lines[i] for i in fixed}, sort_keys=True).encode()
    return {"patches": n, "reversed_seam": cut, "supports": len(labels),
            "fixed_supports_sha256": sha256(raw).hexdigest(),
            "points": len(points), "segments": len(segments)}
