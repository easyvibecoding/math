"""Exact fixed-layout reinsertion by sweeping the two-dimensional space of new lines."""

from fractions import Fraction as F
from itertools import combinations, pairwise
from pathlib import Path
import json
import runpy

previous = runpy.run_path(str(Path(__file__).with_name("replay.py")))
core, edge, line, literal, orders_valid, read_back, verify_intersections = (
    previous[key] for key in ("core", "edge", "line", "literal", "orders_valid", "read_back", "verify_intersections")
)


def gaps(values):
    values = sorted(set(values))
    if not values:
        yield F(0)
        return
    yield values[0] - 1
    for left, right in pairwise(values):
        yield (left + right) / 2
    yield values[-1] + 1


def fixed_sweep(old, rows, edges, receiver, *, local=False):
    crossings = verify_intersections(old)
    if local:
        neighbors = {v for row in rows[receiver] for v in row}
        points = {crossings[a][b] for a, b in combinations(sorted(neighbors), 2)}
        for v in neighbors:
            points.update(crossings[v][w] for row in rows[v] for w in row if w != receiver)
        slopes = {v: old[v] for v in neighbors}
        affected = neighbors | {receiver}
        edges = {e for e in edges if affected.intersection(e)}
        rows = {v: rows[v] for v in affected}
    else:
        points = {p for row in crossings.values() for p in row.values()}
        slopes = old
    points = sorted(points)
    events = {-a / b for a, b, _ in slopes.values() if b}
    events.update((q[1] - p[1]) / (q[0] - p[0])
                  for p, q in combinations(points, 2) if p[0] != q[0])
    first = None
    cells = successes = 0
    for slope in gaps(events):
        for intercept in gaps(y - slope * x for x, y in points):
            cells += 1
            candidate = (-slope, F(1), -intercept)
            layout = old | {receiver: candidate}
            if orders_valid(layout, edges, rows):
                successes += 1
                if first is None:
                    if not local:
                        verify_intersections(layout)
                    first = candidate
    return first, {'cells': cells, 'feasible_cells': successes}


def germ_signs(lines, rows, receiver):
    intersections = verify_intersections(lines)
    corners = tuple(intersections[a][b] for a, b in rows[receiver])
    normal = line(*corners)
    result = {}
    for group, corner in zip(rows[receiver], corners, strict=True):
        for support in group:
            a, b, _ = lines[support]
            direction = (b, -a)
            axis = 0 if b else 1
            parameters = {v: (intersections[support][v][axis] - corner[axis]) / direction[axis]
                          for row in rows[support] for v in row if v != receiver}
            radius = min((abs(t) / 2 for t in parameters.values() if t), default=F(1))
            common = normal[0] * direction[0] + normal[1] * direction[1]
            signs = set()
            for point in (radius, -radius):
                merged = parameters | {receiver: point}
                first, second = ([merged[v] for v in row] for row in rows[support])
                if not (first and second) or max(first) < min(second) or max(second) < min(first):
                    signs.add(1 if point * common > 0 else -1)
            result[support] = sorted(signs)
    return result


def marked_edges(rows):
    return {edge(v, w) for v, groups in rows.items() for group in groups for w in group}


def widen_singletons(drawing, layout):
    points = [tuple(map(F, point)) for point in drawing['points'].values()]
    for name, row in drawing['segments'].items():
        start, end = row['endpoints']
        if start != end:
            continue
        center = tuple(map(F,start))
        a,b,_ = layout[name[0]]
        direction = (b,-a)
        axis = 0 if b else 1
        scale = min((abs(p[axis]-center[axis]) / (2*abs(direction[axis]))
                     for p in points if p[axis]!=center[axis]), default=F(1))
        row['endpoints'] = [[str(center[i]+sign*scale*direction[i]) for i in (0,1)]
                            for sign in (-1,1)]
    return drawing


def check_case(old, rows, required, known=None):
    old = {v:tuple(map(F, coeffs)) for v, coeffs in old.items()}
    edges = marked_edges(rows)
    left = {v:tuple(tuple(w for w in group if w != 'W') for group in groups)
            for v, groups in rows.items() if v != 'W'}
    if not orders_valid(old, {e for e in edges if 'W' not in e}, left):
        raise ValueError('the fixed input is not a valid reduced carrier')
    signs = germ_signs(old, rows, 'W')
    nearby = all(set(signs[a]) & set(signs[b]) for a,b in rows['W'])
    candidate, counts = fixed_sweep(old, rows, edges, 'W')
    local, local_counts = fixed_sweep(old, rows, edges, 'W', local=True)
    if (local is None) != (candidate is None):
        raise ValueError('the boundary sweep and the complete sweep disagree')
    if (nearby, candidate is not None) != required:
        raise ValueError('fixed-layout or germ feasibility changed')
    checks = {}
    for name, receiver in (('first_cell',candidate), ('explicit',known)):
        if receiver is None:
            continue
        layout = old | {'W':tuple(map(F,receiver))}
        if not orders_valid(layout, edges, rows):
            raise ValueError('the emitted layout has invalid blocks')
        # A single nonempty block needs only an unsplit segment.
        occupied = {v:tuple(row for row in groups if row) for v, groups in rows.items()}
        drawing = widen_singletons(literal(layout, edges, occupied), layout)
        checks[name] = {'receiving_line':list(map(str,receiver)), 'literal_pairs':read_back(drawing),
                        'drawing':drawing}
    return {'old_lines':{v:list(map(str, coeffs)) for v, coeffs in sorted(old.items())},
            'blocks':rows, 'corner_ray_signs':signs, 'extends_near_corners':nearby,
            'extends_in_some_cell':candidate is not None, 'boundary_sweep':local_counts, **counts, **checks}


def repeat_set(rows, edges):
    where = {(v,w):(v,i) for v,groups in rows.items() for i,group in enumerate(groups) for w in group}
    graph = {(v,i):set() for v,groups in rows.items() for i,_ in enumerate(groups)}
    for a,b in edges:
        left,right = where[a,b],where[b,a]
        graph[left].add(right)
        graph[right].add(left)
    parts = {v:i for i, part in enumerate(core['components'](graph, graph)) for v in part}
    return sorted(v for v in rows if parts[v,0] == parts[v,1])


def main():
    shared = {'A':(0,1,0), 'B':(1,0,0), 'D':(2,3,-5), 'V':(-5,7,-14)}
    positive = shared | {'C':(1,2,-3), 'U':(-3,5,6), 'T':(-2,1,F(17,2))}
    negative = shared | {'C':(-1,1,-F(1,2)), 'U':(-F(3,8),1,F(3,4)), 'T':(-2,1,-F(3,2))}
    unique = {'A':(('B',),('U','W')), 'B':(('A',),('V','W')), 'C':(('U','W'),('T',)),
              'D':(('W',),()), 'U':(('A','C'),()), 'V':(('B',),()), 'T':(('C',),()),
              'W':(('A','B'),('C','D'))}
    if repeat_set(unique, marked_edges(unique)) != ['W']:
        raise ValueError('the blocked control must have exactly one repeated support')

    # The negative layout forces both positive intercepts and a third-quadrant contact.
    cuts = verify_intersections({v:tuple(map(F, eq)) for v,eq in negative.items()})
    if (cuts['A']['B'], cuts['A']['U'], cuts['B']['V'], cuts['C']['U'], cuts['C']['T']) != (
        (0,0),(2,0),(0,2),(-2,-F(3,2)),(-1,-F(1,2))
    ):
        raise ValueError('the analytic negative control changed its contact positions')

    frame = {'A':(-1,1,0), 'B':(1,1,0), 'C':(-F(1,2),1,F(1,2)), 'D':(F(1,3),1,-F(1,3))}
    near = {'A':(('B','C'),('D','W')), 'B':(('A','C'),('W',)), 'C':(('W','D'),('A','B')),
            'D':(('W','C'),('A',)), 'W':(('A','B'),('C','D'))}
    impossible,_ = core['contact_carrier'](('WADCB','WDBAC'))
    reports = {
        'compatible_germs':check_case(frame,near,(True,True),(0,1,-F(1,10))),
        'one_repetition_distant_extension':check_case(positive,unique,(False,True),(1,1,-1)),
        'same_carrier_not_extendable':check_case(negative,unique,(False,False)),
        'no_fixed_extension':check_case(frame,impossible,(False,False)),
    }
    print(json.dumps(reports,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
