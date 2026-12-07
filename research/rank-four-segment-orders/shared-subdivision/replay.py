"""Exact carrier decision and rational controls for one smoothable repetition."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import count
from pathlib import Path
from string import ascii_lowercase
import json
import runpy
import sys

CLUSTERED = Path(__file__).resolve().parents[1] / 'clustered-blocks'
sys.path.insert(0, str(CLUSTERED))
from port_kernel_replay import Move, compare_orders, lift_orders, local_certificates  # noqa: E402
from six_cycle_replay import generic_port_lines  # noqa: E402

core = runpy.run_path(str(CLUSTERED / 'replay.py'))
edge, line, literal, read_back, verify_intersections, orders_valid = (
    core[k] for k in ('edge', 'line', 'literal', 'read_back', 'verify_intersections', 'orders_valid')
)

BASE_ORDERS = {
    (1, 2): ('0561234', '3154206'),
    (1, 3): ('0213564', '5420361'),
    (1, 4): ('0215643', '4235061'),
    (1, 5): ('0216435', '4250361'),
    (2, 3): ('0215436', '1324605'),
    (2, 4): ('0132546', '2143605'),
}


def cycle_edges(cycle, step=1):
    return {edge(v, cycle[(i+step) % len(cycle)]) for i, v in enumerate(cycle)}


def traverse(neighbors):
    start = min(neighbors)
    row = [start, min(neighbors[start])]
    while len(row) < len(neighbors):
        row.append(next(v for v in neighbors[row[-1]] if v != row[-2]))
    return tuple(row)


def smooth(blocks, edges, receiver):
    """The receiver's two occurrences must share a component for this decision."""
    directed = {(v, w) for a, b in edges for v, w in ((a, b), (b, a))}
    listed = [(v, w) for v, rows in blocks.items() for row in rows for w in row]
    if len(directed) != 2*len(edges) or len(listed) != len(directed) or set(listed) != directed:
        raise ValueError('invalid marked incidences')
    if any(len(rows) != 2 or any(len(row)>2 for row in rows) for rows in blocks.values()):
        raise ValueError('expected two prescribed blocks of at most two marks')
    pairs = tuple(edge(*row) for row in blocks[receiver] if len(row)==2)
    if len(pairs) != 2 or len({v for pair in pairs for v in pair}) != 4:
        raise ValueError('the receiver needs two pairs of distinct neighbors')
    if set(pairs) & edges:
        raise ValueError('an already marked pair prevents smoothing')
    partners = {v: w for a, b in pairs for v, w in ((a, b), (b, a))}
    rows = {v: tuple(tuple(partners[v] if w==receiver else w for w in row) for row in groups)
            for v, groups in blocks.items() if v != receiver}
    marks = {e for e in edges if receiver not in e} | set(pairs)
    return rows, marks, pairs


def subdivision_case(near, pairs):
    """The marked shortcuts belong to one color of this odd square."""
    n = len(near)
    if n==5:
        return False, 'five-support shared subdivision'
    if set(pairs) <= cycle_edges(near):
        return True, 'subdivided near contacts'
    centers = [i for i in range(n) if edge(near[i-1], near[(i+1)%n]) in pairs]
    if len(centers)!=2:
        raise ValueError('the two shortcuts must have the same color')
    distance = centers[1]-centers[0]
    if min(distance,n-distance)==1:
        return False, 'consecutive far centers'
    return True, 'separated far centers'


def decide_one_repeat(blocks, edges, receiver):
    reduced, kept, pairs = smooth(blocks, edges, receiver)
    _, _, marks, _, colors = core['bundles'](reduced, kept)
    if marks[pairs[0]] != marks[pairs[1]]:
        raise ValueError('the receiver did not repeat in the same block component')
    neighbor = {v: set() for v in reduced}
    for a, b in kept:
        neighbor[a].add(b)
        neighbor[b].add(a)
    outcome = {'realizable': True, 'reason': 'realizable smoothed carrier'}
    for vertices in core['components'](reduced, neighbor):
        rows = {v: reduced[v] for v in vertices}
        component_edges = {(a,b) for a in vertices for b in neighbor[a] if a<b}
        test = core['short_cycle_decision'](rows, component_edges, max_length=None)
        if test['realizable']:
            continue
        if not set(pairs) & component_edges:
            return {'realizable': False, 'reason': 'untouched isolated odd square'}
        if not set(pairs) <= component_edges:
            raise ValueError('both shortcuts must lie in the affected component')
        bundle = next(pair for pair, graphs in colors.items() if set(graphs[0])==vertices)
        first, second = colors[bundle]
        for candidate, opposite in ((first,second),(second,first)):
            near = traverse(candidate)
            if cycle_edges(near,2)=={edge(v,w) for v,row in opposite.items() for w in row}:
                break
        else:
            raise ValueError('the identified component is not an odd cycle square')
        feasible, reason = subdivision_case(near, pairs)
        outcome = {'realizable': feasible, 'reason': reason}
        if not feasible:
            return outcome
    return outcome


def near_square(n, step, j):
    ring = tuple(ascii_lowercase[:n])
    if len(ring)!=n:
        raise ValueError('the literal control names at most 26 supports')
    receiver = 'W'
    pairs = ((ring[0],ring[step]),(ring[j],ring[(j+step)%n]))
    cut_edges = {edge(*pair) for pair in pairs}
    chosen = {v for pair in pairs for v in pair}
    rows = {}
    for i, v in enumerate(ring):
        active = tuple(ring[(i+d)%n] for d in (-step,step))
        active = tuple(receiver if edge(v,w) in cut_edges else w for w in active)
        other = 3-step
        rows[v] = (active,tuple(ring[(i+d)%n] for d in (-other,other)))
    rows[receiver] = pairs
    red, blue = cycle_edges(ring,step)-cut_edges, cycle_edges(ring,3-step)
    edges = red | blue | {edge(v,receiver) for v in chosen}
    return ring, rows, edges, pairs, red, blue


def positive_orders(ring, step, cuts, tables):
    first_cut, second_cut = cuts
    protected = {v for pair in cuts for v in pair}
    if step==2:
        for a, _ in cuts:
            protected.add(ring[(ring.index(a)+1)%len(ring)])
    trace = []
    while len(ring)>7:
        scan = ring + ring[:5]
        for i in range(len(ring)):
            a, b, c, d, e, f = scan[i:i+6]
            if c not in protected and d not in protected:
                trace.append(Move('run',step==2,(a,b,c,d,e,f),(c,d)))
                ring = tuple(v for v in ring if v not in (c,d))
                break
        else:
            raise ValueError('the protected intervals contain no shortening')
    start = ring.index(first_cut[0])
    ring = ring[start:] + ring[:start]
    orders = BASE_ORDERS[step,ring.index(second_cut[0])]
    if ring[step]!=first_cut[1] or ring[(ring.index(second_cut[0])+step)%7]!=second_cut[1]:
        raise ValueError('a cut changed during shortening')
    first, second = (tuple(ring[int(v)] for v in order) for order in orders)
    first, second = lift_orders(first,second,trace,tables)
    return first, second, len(trace)


def receiving_layout(rows, edges, groups, red, blue, first, second):
    marks = dict.fromkeys(red,0) | dict.fromkeys(blue,1)
    if not compare_orders(first,second,marks):
        raise ValueError('the order pair fails its signed comparisons')
    if not max(first.index(v) for v in groups[0]) < min(first.index(v) for v in groups[1]):
        raise ValueError('the slope order does not group the two receiving blocks')
    slopes = {v:F(i) for i, v in enumerate(first)}
    offsets = {v:F(i) for i, v in enumerate(second)}
    initial = {v:(-slopes[v],F(1),-offsets[v]) for v in rows if v != 'W'}
    x = F(-len(first)-1)

    def valid(values):
        return orders_valid(values | {'W':(1,0,-x)},edges,rows)

    if not valid(initial):
        raise ValueError('the grouped ranks did not realize a square subdivision')
    generic = core['make_generic'](initial,valid)
    hits = verify_intersections(generic)
    occupied = {p[0] for row in hits.values() for p in row.values()}
    for k in count(1):
        w = (1,0,-x+F(1,2**k))
        if -w[2] not in occupied and orders_valid(generic | {'W':w},edges,rows):
            break
    lines = generic | {'W':w}
    verify_intersections(lines)
    return lines


def square_layout(n, step, j, tables):
    ring, rows, edges, groups, red, blue = near_square(n,step,j)
    first, second, moves = positive_orders(ring,step,groups,tables)
    lines = receiving_layout(rows,edges,groups,red,blue,first,second)
    return {'classification':decide_one_repeat(rows,edges,'W'), 'shortenings':moves,
            'coefficients':{v:list(map(str,data)) for v,data in sorted(lines.items())},
            'literal_pairs':read_back(literal(lines,edges,rows))}


def lift_fixed(rows, edges, receiver, old_lines, pairs):
    hits = verify_intersections(old_lines)
    p, q = (hits[a][b] for a, b in pairs)
    u, v, c = line(p,q)
    old_pairs = {x for row in hits.values() for x in row.values()}
    for k in count(4):
        delta = F(1,2**k)
        normal = next((u+j*delta*v,v-j*delta*u) for j in range(len(old_lines)+1)
                      if all((u+j*delta*v)*b!=(v-j*delta*u)*a for a,b,_ in old_lines.values()))
        offset = next(c+j*delta for j in range(len(old_pairs)+1)
                      if all(normal[0]*x+normal[1]*y+c+j*delta!=0 for x, y in old_pairs))
        new = old_lines | {receiver:(*normal,offset)}
        if orders_valid(new,edges,rows):
            verify_intersections(new)
            return new


def smoothing_control():
    route = 'ZAWBCWDZBDAC'
    rows = defaultdict(list)
    edges = set()
    for a,b,c in zip(route[-1:]+route[:-1],route,route[1:]+route[:1],strict=True):
        rows[b].append((a,c))
        edges.add(edge(b,c))
    reduced, kept, pairs = smooth(rows,edges,'W')
    # Removing W leaves the two spanning paths with one crossed receiver Z.
    target = {v:(0,i) for i,v in enumerate('ACBD')}
    intercept = {v:F(p[1]) for v,p in target.items()}
    slopes = {v:F(i) for i,v in enumerate('CDAB')}
    initial = {v:(-slopes[v],F(1),-intercept[v]) for v in 'ABCD'}

    def check(data):
        if not orders_valid(data,kept,reduced):
            raise ValueError('the valid old layout changed')

    retained = generic_port_lines(target,initial,check,fixed={'Z':(1,0,0)})
    lines = lift_fixed(rows,edges,'W',retained,pairs)
    before = verify_intersections(retained)
    after = verify_intersections(lines)
    unchanged = kept-set(pairs)
    if any(before[a][b]!=after[a][b] for a,b in unchanged):
        raise ValueError('a retained intersection moved')
    return {'fixed_marks':len(unchanged), 'temporary_pairs':pairs,
            'literal_pairs':read_back(literal(lines,edges,rows)),
            'coefficients':{v:list(map(str,data)) for v,data in sorted(lines.items())}}


def decision_controls():
    _, rows, edges, _, _, _ = near_square(8, 1, 2)
    even = decide_one_repeat(rows, edges, 'W')
    if even != {'realizable': True, 'reason': 'realizable smoothed carrier'}:
        raise ValueError('the even smoothed component should be realizable')

    outside, marks = core['contact_carrier'](('12345', '13524'))
    untouched = decide_one_repeat(rows | outside, edges | marks, 'W')
    if untouched != {'realizable': False, 'reason': 'untouched isolated odd square'}:
        raise ValueError('the disjoint odd square should remain impossible')

    blocked = dict(rows)
    blocked['a'] = (blocked['a'][0], (*blocked['a'][1], 'b'))
    blocked['b'] = (blocked['b'][0], (*blocked['b'][1], 'a'))
    # Use only one old mark in the second block so that its reintroduction is in scope.
    for a, b in (('a', 'g'), ('b', 'h')):
        blocked[a] = (blocked[a][0], tuple(v for v in blocked[a][1] if v != b))
        blocked[b] = (blocked[b][0], tuple(v for v in blocked[b][1] if v != a))
    modified = (edges - {edge('a', 'g'), edge('b', 'h')}) | {edge('a', 'b')}
    try:
        decide_one_repeat(blocked, modified, 'W')
    except ValueError as exc:
        if str(exc) != 'an already marked pair prevents smoothing':
            raise
    else:
        raise ValueError('a blocked shortcut should be rejected as outside the decision domain')
    return {'even': even, 'untouched': untouched, 'blocked_out_of_scope': True}


def main():
    tables = local_certificates()
    result = {'fixed_smoothing':smoothing_control(), 'odd_squares':{},
              'decision_controls':decision_controls()}
    for n in (5,7,9,15,23):
        for step in (1,2):
            for j in range(1,n):
                if len({0,step,j,(j+step)%n})!=4:
                    continue
                if n>7 and j not in (2,3,n//2,n-2):
                    continue
                _,rows,edges,_,_,_ = near_square(n,step,j)
                decision = decide_one_repeat(rows,edges,'W')
                expect = n>5 and (step==1 or min(j,n-j)>1)
                if decision['realizable']!=expect:
                    raise ValueError('incorrect classification')
                result['odd_squares'][f'{n}/{step}/{j}'] = (
                    square_layout(n,step,j,tables) if expect else decision
                )
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
