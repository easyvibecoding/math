"""A path of four patches in the literal rank-four incidence model."""

from fractions import Fraction as F
from itertools import count

from path_states import PortRelation, Seam, forward, reconstruct
from marked_fixture import attach_markers
from joint_ports import Window, meet
from build_certificates import homogeneous
from carriers import neighbors
from controls import contact_windows, normal_frame, pair_singles, splice
from glue import at, contact
from verify import literal_hypergraph, require, split_options, verify_intersections


def marked_probe(n=4):
    if n < 1:
        raise ValueError("need at least one patch")
    width = max(2, len(str(2*n)))
    rails = tuple(f"L{i:0{width}}" for i in range(n+1))
    axes = tuple(f"X{i:0{width}}" for i in range(n))
    pairs = tuple((f"P{i:0{width}}", f"Q{i:0{width}}") for i in range(n))
    charts = tuple((axis, y, z) for axis, y, z in zip(axes, rails, rails[1:]))
    base = (*rails, *axes)
    private = tuple(j for pair in pairs for j in pair)
    full = {key: ((0, k*k), (1, k)) for k, key in enumerate(base+private, 1)}
    marked = []
    used = {i: [] for i in base}
    for (p, q), (x, y, z) in zip(pairs, charts):
        marked.extend([(p, q), (x, p), (x, q), (y, p), (z, q)])
        for support, arrival in ((x, p), (x, q), (y, p), (z, q)):
            used[support].append(contact(full[support], full[arrival])[0])
    params = {}
    for i, support in enumerate(base):
        lo, hi = min(used[support]), max(used[support])
        if lo == hi:
            hi = lo + 2
        banned = {contact(full[support], line)[0] for j, line in full.items() if j != support}
        slots = (lo+F(hi-lo)/k for k in count(2))
        for stem in ("A", "B"):
            point = next(x for x in slots if x not in banned)
            marker = f"{stem}{i:0{width}}"
            marked.append((support, marker))
            params[marker] = at(full[support], point)
    markers = tuple(params)
    marked.extend(zip(markers, markers[1:]+markers[:1]))
    edges = tuple(sorted(tuple(sorted(e)) for e in marked))
    full = attach_markers(full, params)
    fixed = {i: line for i, line in full.items() if i not in private}
    labels = (*base, *private, *markers)
    adjacent = neighbors(edges, labels)
    integer_lines = {i: homogeneous(l) for i, l in full.items()}
    crossing = verify_intersections(integer_lines)
    code = tuple(options[0] for options in split_options(integer_lines, crossing, adjacent, labels))
    literal_hypergraph(integer_lines, edges, code, labels)

    frames, relations = [], []
    for pair, chart in zip(pairs, charts):
        local, to_chart, from_chart = normal_frame(fixed, chart)
        ((A, D), order), = contact_windows(local, adjacent, code, chart[0], pair, labels=labels)
        frames.append((to_chart, from_chart))
        (b0, _), (bs, _) = from_chart(((0, 0), (0, 1)))
        (c0, _), (cs, _) = from_chart(((0, 1), (1, -1)))
        relations.append(PortRelation((A, D), (Window(), Window()),
                                     pair_singles(adjacent, code, pair, chart, labels), order,
                                     (b0, bs), (c0, cs)))
    seams = []
    for i, rail in enumerate(rails[1:-1], 1):
        arrivals = pairs[i-1][1], pairs[i][0]
        orientations = tuple(Seam(lo, hi, -order) for (lo, hi), order in
                             contact_windows(fixed, adjacent, code, rail, arrivals, labels=labels))
        require(len(orientations) == 1, "the two retained markers should fix the split orientation")
        seams.append(orientations)
    ((first,), _), = contact_windows(fixed, adjacent, code, rails[0], (pairs[0][0],), labels=labels)
    ((last,), _), = contact_windows(fixed, adjacent, code, rails[-1], (pairs[-1][1],), labels=labels)
    history = forward(relations, seams, first)
    rebuilt = reconstruct(relations, seams, history, last)
    require(rebuilt is not None, "lost a genuinely realizable marked path")
    windows = [[Window(), Window()] for _ in range(n)]
    windows[0][0], windows[-1][1] = first, last
    for i, ((left, _), (right, _), (mode,)) in enumerate(zip(rebuilt, rebuilt[1:], seams)):
        a, b = left[1], right[0]
        require(mode.order*(b-a) > 0, "the path has a wrong port order")
        cut = (a+b)/2
        lower, upper = Window(upper=cut), Window(lower=cut)
        first_half, second_half = (lower, upper) if a < b else (upper, lower)
        windows[i][1], windows[i+1][0] = meet(mode.prefix, first_half), meet(mode.successor, second_half)
    laid = dict(fixed)
    for pair, chart, frame, relation, ports, (_, proposal) in zip(
            pairs, charts, frames, relations, windows, rebuilt):
        to_chart, from_chart = frame
        transformed = {i: to_chart(line) for i, line in laid.items()}
        inserted = splice(transformed, pair, chart, (*relation.anchors, *relation.local(ports)),
                          relation.singles, relation.order, proposal)
        laid.update({i: from_chart(inserted[i]) for i in pair})
    exact = {i: homogeneous(l) for i, l in laid.items()}
    require(all(exact[i] == integer_lines[i] for i in fixed), "a fixed path support moved")
    pts, segs = literal_hypergraph(exact, edges, code, labels)
    return {"patches": n, "fixed_supports": len(fixed), "marked_contacts": len(edges),
            "supports": len(full), "points": len(pts), "segments": len(segs),
            "max_input_windows": max(map(len, history))}
