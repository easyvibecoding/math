"""Exact order certificates for two already marked pairs on a single receiving line."""

from functools import cache
from itertools import pairwise, permutations, product
from pathlib import Path
from random import Random
from string import ascii_lowercase
import json
import runpy

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE / 'replay.py'))
edge, receiving_layout, literal, read_back, Move, lift_orders, local_certificates = (
    prior[key] for key in ('edge','receiving_layout','literal','read_back',
                           'Move','lift_orders','local_certificates')
)
ORDERS = json.loads((HERE / 'quotient-square-orders.json').read_text())
RESIDUAL = {
    'AGDFCEBMJLIKH': ('FGHDIEKCJLMB','KHLIDCFGBMJE'),
    'AGDFCEBMKILJH': ('GIKFHDECJMLB','DCBMKLIJHGFE'),
    'AGECFDBMJLIKH': ('JCIHGLMEKDBF','EGFCBDLMJKIH'),
    'AGECFDBMKILJH': ('HLGMCBEDFJKI','JEGHILKFCDBM'),
}
CLOSED = runpy.run_path(str(HERE.parent / 'clustered-blocks' / 'port_kernel_replay.py'))



def split_square(n, step, j, switches):
    split = {0:(0,n), j:(j,n+1)}
    flip = dict(zip(split, switches, strict=True))

    def end(v, outgoing, blue):
        if v not in split:
            return v
        return split[v][int(outgoing != (blue and flip[v]))]

    def outside_edges(stride, blue):
        return {edge(end(v,True,blue),end((v+stride)%n,False,blue)) for v in range(n)}

    groups = tuple(split.values())
    return groups, outside_edges(step,False), outside_edges(3-step,True) | set(groups)


def lifted_square_orders(n, step, j, switches, tables):
    ring = tuple(range(n))
    protected = {(v+d)%n for v in (0,j) for d in range(-2,3)}
    trace = []
    while len(ring) > 11:
        scan = ring + ring[:5]
        for i in range(len(ring)):
            a,b,c,d,e,f = scan[i:i+6]
            if c not in protected and d not in protected:
                trace.append(Move('run',step==2,(a,b,c,d,e,f),(c,d)))
                ring = tuple(v for v in ring if v not in (c,d))
                break
        else:
            raise ValueError('two protected intervals prevented a shortening below the bound')
    seed = ORDERS[key(len(ring),step,ring.index(j),switches)]
    alphabet = ring + (n,n+1)
    first,second = (tuple(alphabet[v] for v in seed[order]) for order in ('slope','intercept'))
    return (*lift_orders(first,second,trace,tables), len(trace))


def key(n, step, j, switches):
    return f'{n}/{step}/{j}/{switches[0]}{switches[1]}'


def check_orders(groups, red, blue, first, second):
    labels = set(range(len(first)))
    if set(first)!=labels or len(second)!=len(first) or set(second)!=labels:
        raise ValueError('the certificate orders must be permutations')
    before = {v:i for i,v in enumerate(first)}
    after = {v:i for i,v in enumerate(second)}
    if not all(before[a]<before[b] for a,b in product(*groups)):
        raise ValueError('the first order did not separate the two paired blocks')
    for color, graph in ((False,red),(True,blue)):
        for a,b in graph:
            if ((before[a]<before[b]) != (after[a]<after[b])) != color:
                raise ValueError('an edge has the wrong signed comparison')


def literal_layout(groups, red, blue, first, second, *, blue_path=False):
    check_orders(groups,red,blue,first,second)
    n = len(first)
    if n > len(ascii_lowercase):
        raise ValueError('too many supports for the literal test labels')
    labels = ascii_lowercase[:n]
    group_names = tuple(tuple(labels[v] for v in group) for group in groups)
    red_names,blue_names = ({edge(labels[a],labels[b]) for a,b in graph} for graph in (red,blue))
    boundary = {edge('W',v) for group in group_names for v in group}
    edges = red_names | blue_names | boundary
    rows = {}
    blue_sizes = {1,2} if blue_path else {2}
    for v in labels:
        near = [w for w in labels if edge(v,w) in red_names]
        far = [w for w in labels if edge(v,w) in blue_names]
        if edge('W',v) in boundary:
            near.append('W')
        if len(near)!=2 or len(far) not in blue_sizes:
            raise ValueError('the added line changed a two-contact block budget')
        rows[v] = (near,far)
    if blue_path and sum(len(parts[1])==1 for parts in rows.values())!=2:
        raise ValueError('a blue path must have two ends')
    rows['W'] = group_names
    lines = receiving_layout(rows,edges,group_names,red_names,blue_names,
                             tuple(labels[v] for v in first),tuple(labels[v] for v in second))
    result = {'coefficients':{v:list(map(str,line)) for v,line in sorted(lines.items())},
              'literal_pairs':read_back(literal(lines,edges,rows))}
    return result


def compatible_second(first, red, blue):
    position = {v:i for i,v in enumerate(first)}
    out = [[] for _ in first]
    degree = [0]*len(first)
    for color,graph in ((False,red),(True,blue)):
        for a,b in sorted(graph):
            if (position[a]>position[b]) != color:
                a,b = b,a
            out[a].append(b)
            degree[b] += 1
    ready = [v for v in first if degree[v]==0]
    result = []
    while ready:
        v = ready.pop()
        result.append(v)
        for w in out[v]:
            degree[w] -= 1
            if degree[w]==0:
                ready.append(w)
    return tuple(result) if len(result)==len(first) else None


def small_profiles(n, marked_pairs=2):
    old = tuple(range(n))
    for cut in range(2,n//2+1):
        groups = ((cut-1,cut),(0,n-1))
        red = {edge(a,b) for a,b in pairwise(old) if b!=cut}
        for walk in permutations(old[1:]):
            if walk[0] > walk[-1]:
                continue
            cycle = (0,*walk)
            blue = {edge(a,b) for a,b in pairwise((*cycle,0))}
            if len(set(groups) & blue)==marked_pairs and not red.intersection(blue):
                yield cut,cycle,groups,red,blue



@cache
def grouped_permutations(n, groups):
    return tuple(first for first in permutations(range(n))
                 if max(first.index(a) for a in groups[0]) < min(first.index(b) for b in groups[1]))


def small_orders(n, groups, red, blue):
    for first in grouped_permutations(n,groups):
        second = compatible_second(first,red,blue)
        if second is not None:
            return first,second
    return None


def path_edges(walk):
    return {edge(a,b) for a,b in pairwise(walk)}


def switch_back(red_path, blue_path):
    groups = (edge(blue_path[0],blue_path[-1]),edge(red_path[0],red_path[-1]))
    red,blue = path_edges(red_path),path_edges(blue_path)
    if groups[0] not in red or groups[1] not in blue or red.intersection(blue):
        raise ValueError('the two protected contacts must stay distinct and retain their switched colors')
    return groups,red-{groups[0]},blue|{groups[0]}


def residual_controls():
    catalogue = HERE.parent / 'clustered-blocks' / 'port-residual-witnesses.txt'
    rows = [row.split()[0] for row in catalogue.read_text().splitlines()]
    if len(set(rows))!=365 or len(rows)!=365:
        raise ValueError('the pinned catalogue must have 365 different profiles')
    records = {}
    for code in rows:
        n = len(code)-1
        red_path = tuple(range(n))
        blue_path = tuple(ord(v)-ord('B') for v in code[1:])
        if edge(blue_path[0],blue_path[-1]) not in path_edges(red_path):
            continue
        if edge(red_path[0],red_path[-1]) not in path_edges(blue_path):
            continue
        groups,red,blue = switch_back(red_path,blue_path)
        first,second = (tuple(ord(v)-ord('B') for v in order) for order in RESIDUAL[code])
        records[code] = literal_layout(groups,red,blue,first,second)
    if set(records)!=set(RESIDUAL):
        raise ValueError('the two-contact filter must identify exactly the four saved profiles')
    return records


def shorten_switched(n, cut, blue_cycle, tables):
    blue_cycle = tuple(blue_cycle)
    root = n
    pair = (cut-1,cut)
    walk = blue_cycle+blue_cycle[:1]
    switch_at = next(i for i,(a,b) in enumerate(pairwise(walk)) if edge(a,b)==pair)
    completed_blue = (*blue_cycle[:switch_at+1],root,*blue_cycle[switch_at+1:])
    rr,bb,trace = CLOSED['shorten_closed']((root,*range(n)),completed_blue,root)
    if any(root in move.labels for move in trace):
        raise ValueError('the closing support appeared as a template anchor')
    red_path,blue_path = (CLOSED['open_at'](cycle,root) for cycle in (rr,bb))
    size = len(red_path)
    if size<6 or size>12:
        raise ValueError('the reduced control must be in the verified size range')
    index = {v:i for i,v in enumerate(red_path)}
    blue = tuple(index[v] for v in blue_path)
    groups,re,be = switch_back(tuple(range(size)),blue)
    if size<=9:
        first,second = small_orders(size,groups,re,be)
    else:
        code = ''.join(chr(ord('B')+v) for v in blue)
        first,second = (tuple(ord(v)-ord('B') for v in order) for order in RESIDUAL['A'+min(code,code[::-1])])
    first,second = lift_orders(tuple(red_path[v] for v in first),tuple(red_path[v] for v in second),trace,tables)
    red = path_edges(range(n))-{pair}
    blue = path_edges((*blue_cycle,blue_cycle[0]))
    return {'blue_cycle':blue_cycle,'remaining':size,'moves':[move.kind for move in trace],
            **literal_layout((pair,(0,n-1)),red,blue,first,second)}



def switched_run_control(tables):
    code = next(iter(RESIDUAL))
    n = len(code)-1
    blue_path = tuple(ord(v)-ord('B') for v in code[1:])
    groups, red, blue = switch_back(tuple(range(n)),blue_path)
    for b,e in sorted(red):
        for a,f in product(range(n),repeat=2):
            if len({a,b,e,f})!=4:
                continue
            changed_blue = {edge(a,e),edge(b,f)}
            if changed_blue <= blue-set(groups):
                break
        else:
            continue
        break
    else:
        raise ValueError('no double-blocked run control')
    c,d = n,n+1
    enlarged_red = (red-{edge(b,e)}) | {edge(b,c),edge(c,d),edge(d,e)}
    enlarged_blue = (blue-changed_blue) | {edge(a,c),edge(c,e),edge(b,d),edge(d,f)}
    trace = (Move('run',False,(a,b,c,d,e,f),(c,d)),)
    first,second = (tuple(ord(v)-ord('B') for v in order) for order in RESIDUAL[code])
    first,second = lift_orders(first,second,trace,tables)
    return {'base':code,'anchors':[a,b,e,f],'template':'run',
            **literal_layout(groups,enlarged_red,enlarged_blue,first,second)}


def switched_controls(tables):
    rng = Random(611)
    out = {}
    for n,cut in ((17,4),(25,10)):
        pair = (cut-1,cut)
        other = (0,n-1)
        red = path_edges(range(n))-{pair}
        objects = [pair,other,*((v,) for v in range(n) if v not in pair+other)]
        replacement = {pair[1]:pair[0],other[1]:other[0]}

        def quotient(edges):
            return {edge(replacement.get(a,a),replacement.get(b,b)) for a,b in edges}

        for _ in range(3000):
            rng.shuffle(objects)
            cycle = tuple(v for part in objects for v in part)
            blue = path_edges((*cycle,cycle[0]))
            conflict = quotient(red) & quotient(blue-{pair,other})
            if not red.intersection(blue) and conflict:
                out[f'{n}/{cut}'] = shorten_switched(n,cut,cycle,tables)
                break
        else:
            raise ValueError('the seeded quotient-conflict control was not generated')
    return out


def one_blocked_lift_failure():
    groups = ((2,3),(0,5))
    red = path_edges((0,6,1,2)) | path_edges((3,4,5))
    blue = path_edges((0,3,1,4,6,2,5,0))
    red_closed,blue_closed = (7,2,1,6,0,5,4,3),(7,0,3,1,4,6,2,5)
    r,b,trace = CLOSED['shorten_closed'](red_closed,blue_closed,7)
    if len(trace)!=1 or trace[0].kind!='point' or trace[0].removed!=(6,):
        raise ValueError('the targeted shortening must remove just support 6')
    r,b = (CLOSED['open_at'](cycle,7) for cycle in (r,b))
    if path_edges(r)-{(0,5)} != path_edges((0,1,2)) | path_edges((3,4,5)):
        raise ValueError('the shortened red graph is not the even rewired control')
    if path_edges(b)|{(0,5)} != path_edges((0,3,1,4,2,5,0)):
        raise ValueError('the shortened blue graph is not the even rewired control')
    first,second = (1,2,3,0,5,6,4),(5,0,3,4,1,6,2)
    return {'old_supports':7,'removed':6,
            **literal_layout(groups,red,blue,first,second)}


def main():
    results = {'odd_base_cases':{},'lifted_cases':{},'small_double_blocked':{}}
    switches = tuple(product((0,1),repeat=2))
    tables = local_certificates()
    for n in (5,7,9,11):
        for step,j,flip in product((1,2),range(1,n),switches):
            groups,red,blue = split_square(n,step,j,flip)
            name = key(n,step,j,flip)
            seed = ORDERS[name]
            results['odd_base_cases'][name] = literal_layout(groups,red,blue,seed['slope'],seed['intercept'])
    if set(results['odd_base_cases']) != set(ORDERS):
        raise ValueError('the bounded certificates do not cover exactly the base cases')

    for n,step,j,flip in ((13,1,1,(0,0)),(13,2,6,(0,1)),(23,1,5,(1,0)),(23,2,12,(1,1))):
        first,second,moves = lifted_square_orders(n,step,j,flip,tables)
        groups,red,blue = split_square(n,step,j,flip)
        results['lifted_cases'][key(n,step,j,flip)] = {'moves':moves,
            **literal_layout(groups,red,blue,first,second)}

    for n in (4,5,6,7,8,9):
        for cut,cycle,groups,red,blue in small_profiles(n):
            orders = small_orders(n,groups,red,blue)
            if orders is None:
                if (n,cut,cycle)!=(4,2,(0,2,1,3)):
                    raise ValueError('new undecided profile, an order failure is not a geometric proof')
                record = {'existing_obstruction':'UABUCD + ACBD, clustered-blocks'}
            else:
                record = literal_layout(groups,red,blue,*orders)
            results['small_double_blocked'][f'{n}/{cut}/' + ''.join(map(str,cycle))] = record
    results['switched_residuals'] = residual_controls()
    results['switched_lifts'] = switched_controls(tables)
    results['switched_run'] = switched_run_control(tables)
    results['one_blocked_lift_failure'] = one_blocked_lift_failure()
    print(json.dumps(results,sort_keys=True,separators=(',',':')))


if __name__ == '__main__':
    main()
