"""Resolve freely chosen block partitions by splitting repeated occurrences."""

from pathlib import Path
from fractions import Fraction as F
import json
import runpy

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE/'double-blocked-replay.py'))
core = prior['prior']['core']
edge, small_orders, literal_layout = (prior[k] for k in ('edge','small_orders','literal_layout'))


def occurrences(supports, edges, blocks):
    graph = {(v,i):set() for v in supports for i in ((0,1) if v in blocks else (-1,))}
    location = {(v,w):i for v,partition in blocks.items() for i,row in enumerate(partition) for w in row}
    for a,b in edges:
        v = (a,location.get((a,b),-1))
        w = (b,location.get((b,a),-1))
        graph[v].add(w)
        graph[w].add(v)
    parts = list(core['components'](graph,graph))
    return graph, {v:i for i,part in enumerate(parts) for v in part}, len(parts)


def find_path(graph, start, end):
    predecessor = {start:None}
    todo = [start]
    while todo and end not in predecessor:
        v = todo.pop()
        for w in sorted(graph[v]):
            if w not in predecessor:
                predecessor[w] = v
                todo.append(w)
    path = [end]
    while path[-1]!=start:
        path.append(predecessor[path[-1]])
    return path[::-1]


def complete_blocks(supports, edges, fixed, start_free=None):
    _, partial, _ = occurrences(supports,edges,fixed)
    if any(partial[v,0]==partial[v,1] for v in fixed):
        raise ValueError('a prescribed pair lies in one partially split component')
    free = sorted(set(supports)-set(fixed))
    blocks = dict(fixed)
    for v in free:
        adjacent = sorted(w for e in edges if v in e for w in e if w!=v)
        blocks[v] = (tuple(adjacent[:2]),tuple(adjacent[2:]))
    if start_free:
        blocks.update(start_free)
    changes = []
    graph, part, size = occurrences(supports,edges,blocks)
    while (repeat:=next((v for v in free if part[v,0]==part[v,1]),None)) is not None:
        path = find_path(graph,(repeat,0),(repeat,1))
        inside = {path[1][0],path[-2][0]}
        outside = {w for row in blocks[repeat] for w in row}-inside
        blocks[repeat] = (tuple(sorted(inside)),tuple(sorted(outside)))
        graph, part, updated = occurrences(supports,edges,blocks)
        if updated!=size+1 or any(part[v,0]==part[v,1] for v in fixed):
            raise ValueError('the local split did not separate the component')
        changes.append(repeat)
        size = updated
    return blocks, changes


def decision(supports, edges, fixed, start_free=None):
    blocks,changes = complete_blocks(supports,edges,fixed,start_free)
    neighbors = {v:{w for e in edges if v in e for w in e if w!=v} for v in supports}
    rescued = []
    for component in core['components'](supports,neighbors):
        kept = {e for e in edges if set(e)<=component}
        result = core['short_cycle_decision']({v:blocks[v] for v in component},kept,max_length=None)
        if not result['realizable']:
            if component<=fixed.keys():
                return {'realizable':False,'changes':changes,'obstruction':sorted(component)}
            rescued.append(min(component-fixed.keys()))
    return {'realizable':True,'changes':changes,'rescued':rescued,'blocks':blocks}


def unavoidable_prescribed_repeat():
    fixed = {'X':(('F','A'),('L',)), 'A':(('X','B'),('F',)),
             'B':(('A','C'),('F',)), 'C':(('B',),('F',))}
    edges = {edge(v,w) for v, rows in fixed.items() for row in rows for w in row}
    forced = set(fixed)
    _,part,_ = occurrences(forced,{e for e in edges if set(e)<=forced},fixed)
    if any(part[v,0]==part[v,1] for v in fixed):
        raise ValueError('the example must have no repeated pair in its prescribed subgraph')
    mandatory = {}
    for neighbor in 'ABC':
        blocks = fixed | {'F':(('X',neighbor),tuple(v for v in 'ABC' if v!=neighbor)),
                          'L':(('X',),())}
        _,parts,_ = occurrences(set('FXABCL'),edges,blocks)
        repeated = sorted(v for v in fixed if parts[v,0]==parts[v,1])
        if repeated!=[neighbor]:
            raise ValueError('the free support must connect one prescribed pair')
        mandatory[neighbor] = repeated

    layout = {'F':(1,0,0), 'A':(0,1,0), 'B':(1,1,-1), 'C':(F(5,2),1,-2),
              'X':(2,1,-3), 'L':(-1,1,-5)}
    actual = fixed | {'F':(('A','B'),('C','X')), 'L':(('X',),)}
    prior['prior']['verify_intersections'](layout)
    drawings = runpy.run_path(str(HERE/'blocked-replay.py'))
    drawing = prior['literal'](layout,edges,actual)
    drawing = drawings['widen_singletons'](drawing,layout)
    return {'repeated_in_each_pairing':mandatory,
            'literal_pairs':prior['read_back'](drawing), 'drawing':drawing}


def main():
    split = core['contact_carrier'](('WABCD','WBDAC'))[0]
    edges = {edge(a,b) for a in 'ABCDW' for b in 'ABCDW' if a<b}
    ordinary = decision('ABCDW',edges,split)
    if ordinary['realizable']:
        raise ValueError('the fully prescribed pentagons are an obstruction')

    # The free line W has neighbors from its two possible red paths.
    fixed = {'A':(('W','B'),('C','D')), 'B':(('A','W'),('C','D')),
             'C':(('W','D'),('A','B')), 'D':(('C','W'),('A','B'))}
    free = decision('ABCDW',edges,fixed,{'W':(('A','C'),('B','D'))})
    if free['changes']!=['W'] or not free['realizable'] or free['rescued']:
        raise ValueError('the change at the free support should split the red walk')
    rescued = decision('ABCDW',edges,{},split)
    if not rescued['realizable'] or len(rescued['rescued'])!=1:
        raise ValueError('an odd square with free supports must pass the crossed re-pairing')
    g=((0,1),(2,3))
    red={(0,1),(2,3)}
    blue={(0,2),(0,3),(1,2),(1,3)}
    witness = literal_layout(g,red,blue,*small_orders(4,g,red,blue))
    print(json.dumps({'pure_obstruction':ordinary,'free_repetition_removed':free,
                      'free_odd_square_rescued':rescued,'literal_witness':witness, 'mandatory_repeat_positive':unavoidable_prescribed_repeat()},
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()
