"""Local support smoothings with all guide lines fixed during the return."""

from fractions import Fraction as F
from itertools import count


def smooth_private(profile, is_split, same_block=None):
    trace = []
    while True:
        split = {u for u,rows in profile.items() if is_split(rows)}
        adjacency = {u:[v for block in profile[u] for v in block if v in split] for u in split}
        if all(len(row)<=1 for row in adjacency.values()) or (
                same_block is not None and same_block(profile,is_split) is not None):
            return profile,trace
        marks = {frozenset((u,v)) for u,rows in profile.items() for row in rows for v in row}
        candidates = []
        for u in split:
            pairs = tuple(block for block in profile[u] if len(block)==2)
            if pairs and all(frozenset(pair) not in marks for pair in pairs):
                candidates.append((sum(map(len,profile[u])),u,pairs))
        if not candidates:
            raise ValueError("the private constrained graph has no further supported smoothing")
        _,v,pairs = min(candidates)
        single = next((row[0] for row in profile[v] if len(row)==1),None)
        partner = {a:b for x,y in pairs for a,b in ((x,y),(y,x))}
        reduced = {u:tuple(tuple(partner[u] if z==v else z
                                 for z in row if z!=v or u in partner) for row in rows)
                   for u,rows in profile.items() if u!=v}
        trace.append((profile,reduced,v,pairs,single))
        profile = reduced


def undo_private(placement, trace, operations):
    meet, through, foot, anchor, move, dot, regular_near, valid = operations
    lines = dict(placement)
    counts = {"cubic":0,"quartic":0}
    for original,reduced,v,pairs,single in reversed(trace):
        targets = [meet(lines,*edge) for edge in pairs]
        pin = None
        if single is not None:
            j = next(i for i,row in enumerate(original[single]) if v in row)
            root,axis = anchor(reduced,lines,single,foot(lines[single]))
            for k in count(1):
                candidate = move(root,axis,F(2*j-1,2**k))
                if all(dot(l,(*candidate,1)) for u,l in lines.items() if u!=single):
                    pin = candidate
                    break
            targets.append(pin)
            counts["cubic"]+=1
        else:
            counts["quartic"]+=1
        initial = through(*targets)
        lines[v] = regular_near(initial,lines,lambda l:valid(original,lines|{v:l}),pin=pin)
    return lines,counts
