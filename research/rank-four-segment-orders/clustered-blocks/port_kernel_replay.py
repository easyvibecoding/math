"""Certified local shortening with four protected ends."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, pairwise, permutations
from pathlib import Path
import argparse
import json
import random

from closed_cycle_replay import compare_orders, mixed_example, restore_vertex
from seven_cycle_replay import compatible_projection, projection_orders
from six_cycle_replay import (blocks_from_walks, contact_carrier, edge, exact_path_ports,
                              four_port_lines, generic_port_lines, literal, pairs, prior, projected_lines, read_back,
                              short_cycle_decision, signed_area, verify_intersections)


TEMPLATES = {
    "run": ("abcdef", "abef", ("bcde",), ("ace", "bdf"), ("be",), ("ae", "bf")),
    "run_shared": ("abcde", "abe", ("bcde",), ("ecadb",), ("be",), ("eab",)),
    "packet": ("pqrsuabj", "pqrs", ("puabjq",), ("rbujas",), ("pq",), ("rs",)),
    "packet_shared_near": ("pqsuabj", "pqs", ("puabjq",), ("pbujas",), ("pq",), ("ps",)),
    "packet_shared_cross": ("pqruabj", "pqr", ("puabjq",), ("rbujap",), ("pq",), ("rp",)),
    "triple": ("abcdxyz", "abcd", ("axbyzc",), ("bzxyd",), ("abc",), ("bd",)),
}
TEMPLATE_COUNTS = {"run":56,"run_shared":4,"packet":144,"packet_shared_near":8,"packet_shared_cross":8,"triple":64}


def path_marks(red, blue):
    return {edge(a,b):color for color,walks in enumerate((red,blue))
            for walk in walks for a,b in pairwise(walk)}


def extend_topological(labels, first, marks, prescribed):
    rank={v:i for i,v in enumerate(first)}
    bit={v:1<<i for i,v in enumerate(labels)}
    pred={v:0 for v in labels}
    for (a,b),color in marks.items():
        if (rank[a]<rank[b])!=(color==0):
            a,b=b,a
        pred[b]|=bit[a]
    for a,b in pairwise(prescribed):
        pred[b]|=bit[a]
    taken=0
    result=[]
    while len(result)<len(labels):
        ready=[v for v in labels if not bit[v]&taken and not pred[v]&~taken]
        if not ready:
            return None
        for v in ready:
            taken|=bit[v]
        result.extend(ready)
    return tuple(result)


def local_certificates():
    tables={}
    for kind,(labels,anchors,red,blue,short_red,short_blue) in TEMPLATES.items():
        old=path_marks(short_red,short_blue)
        new=path_marks(red,blue)
        orders=list(permutations(anchors))
        remaining={first:{second for second in orders if compare_orders(first,second,old)}
                   for first in orders}
        table={}
        count=sum(map(len,remaining.values()))
        for first in permutations(labels):
            anchor_order=tuple(v for v in first if v in anchors)
            for second in sorted(remaining[anchor_order]):
                extension=extend_topological(labels,first,new,second)
                if extension is None:
                    continue
                if (not compare_orders(first,extension,new)
                        or tuple(v for v in extension if v in anchors)!=second):
                    raise ValueError("the local order witness failed read-back")
                table[anchor_order,second]=first,extension
                remaining[anchor_order].remove(second)
            if len(table)==count:
                break
        if len(table)!=count or count!=TEMPLATE_COUNTS[kind]:
            raise ValueError("a local template does not cover all permitted anchor orders")
        tables[kind]=table
    return tables


@dataclass(frozen=True)
class Move:
    kind: str
    swapped: bool
    labels: tuple
    removed: tuple


def cycle_neighbors(cycle):
    return {v:(cycle[i-1],cycle[(i+1)%len(cycle)]) for i,v in enumerate(cycle)}


def next_move(red, blue, protected, allow_triple=True):
    n=len(red)
    re,be=pairs(red),pairs(blue)
    rn,bn=cycle_neighbors(red),cycle_neighbors(blue)
    if n-1>=7:
        for v in red:
            if v not in protected and edge(*rn[v]) not in be and edge(*bn[v]) not in re:
                return Move("point",False,(*rn[v],*bn[v],v),(v,))

    for swapped,cycle,other,own_edges,other_edges in (
        (False,red,bn,re,be),(True,blue,rn,be,re),
    ):
        seq=cycle+cycle[:5]
        if n-2>=7:
            for i in range(n):
                b,c,d,e=seq[i:i+4]
                if protected.intersection((c,d)) or e not in other[c] or b not in other[d]:
                    continue
                a=next(v for v in other[c] if v!=e)
                f=next(v for v in other[d] if v!=b)
                if edge(b,e) in other_edges or {edge(a,e),edge(b,f)}&own_edges:
                    continue
                if a==f:
                    return Move("run_shared",swapped,(a,b,c,d,e),(c,d))
                return Move("run",swapped,(a,b,c,d,e,f),(c,d))
        if n-4>=7:
            for i in range(n):
                p,u,a,b,j,q=seq[i:i+6]
                if protected.intersection((u,a,b,j)) or set(other[u])!={b,j} or set(other[j])!={u,a}:
                    continue
                r=next(v for v in other[b] if v!=u)
                s=next(v for v in other[a] if v!=j)
                if edge(p,q)==edge(r,s) or edge(p,q) in other_edges or edge(r,s) in own_edges:
                    continue
                if q in (r,s):
                    p,q,r,s,u,a,b,j=q,p,s,r,j,b,a,u
                if p==r:
                    return Move("packet_shared_near",swapped,(p,q,s,u,a,b,j),(u,a,b,j))
                if p==s:
                    return Move("packet_shared_cross",swapped,(p,q,r,u,a,b,j),(u,a,b,j))
                return Move("packet",swapped,(p,q,r,s,u,a,b,j),(u,a,b,j))
    if allow_triple and n-3>=7:
        for swapped,cycle,other,own_edges,other_edges in (
            (False,red,bn,re,be),(True,blue,rn,be,re),
        ):
            seq=cycle+cycle[:5]
            for i in range(n):
                for a,x,b,y,z,c in (seq[i:i+6],seq[i:i+6][::-1]):
                    if protected.intersection((x,y,z)) or set(other[z])!={b,x} or y not in other[x]:
                        continue
                    d=next(v for v in other[y] if v!=x)
                    if d in (a,x,b,y,z,c) or {edge(a,b),edge(b,c)}&other_edges or edge(b,d) in own_edges:
                        continue
                    return Move("triple",swapped,(a,b,c,d,x,y,z),(x,y,z))
    return None


def shorten_closed(red, blue, root):
    if len(set(red))!=len(red) or set(red)!=set(blue) or len(red)!=len(blue) or pairs(red)&pairs(blue):
        raise ValueError("expected two edge-disjoint spanning cycles")
    red,blue=tuple(red),tuple(blue)
    protected={root,*cycle_neighbors(red)[root],*cycle_neighbors(blue)[root]}
    trace=[]
    while (move:=next_move(red,blue,protected)) is not None:
        red=tuple(v for v in red if v not in move.removed)
        blue=tuple(v for v in blue if v not in move.removed)
        if (pairs(red)&pairs(blue) or protected!={root,*cycle_neighbors(red)[root],*cycle_neighbors(blue)[root]}
                or not protected<=set(red)):
            raise ValueError("invalid shortening or moved root neighbors")
        trace.append(move)
    return red,blue,trace


def open_at(cycle, root):
    i=cycle.index(root)
    return cycle[i+1:]+cycle[:i]


def merge_order(old, local):
    oldset=set(old)
    pending=[]
    before={}
    for v in local:
        if v in oldset:
            before[v]=tuple(pending)
            pending.clear()
        else:
            pending.append(v)
    return tuple(x for v in old for x in (*before.get(v,()),v))+tuple(pending)


def lift_orders(first, second, trace, tables):
    for move in reversed(trace):
        if move.kind=="point":
            a,b,c,d,v=move.labels
            first,second=restore_vertex(first,second,v,{c,d},{a,b,c,d})
            continue
        labels,anchors,*_=TEMPLATES[move.kind]
        assignment=dict(zip(labels,move.labels,strict=True))
        inverse={assignment[v]:v for v in anchors}
        if move.swapped:
            second=second[::-1]
        key=tuple(tuple(inverse[v] for v in order if v in inverse) for order in (first,second))
        wanted=tables[move.kind][key]
        first,second=(merge_order(order,tuple(assignment[v] for v in extension))
                      for order,extension in zip((first,second),wanted,strict=True))
        if move.swapped:
            second=second[::-1]
    return first,second


def literal_port_drawing(lines, walks, by_color):
    blocks,edges=blocks_from_walks(walks)
    extended=dict(lines)
    for index,((v,color),(x,y)) in enumerate(by_color.items()):
        name=f"W{index}"
        for slope in range(len(by_color)+len(extended)*(len(extended)+1)//2):
            line=(slope,1,-slope*x-y)
            if any(slope*u+w+line[2]==0 for u,w in by_color.values() if (u,w)!=(x,y)):
                continue
            try:
                verify_intersections(extended|{name:line})
                break
            except ValueError:
                pass
        else:
            raise ValueError("a prescribed port has no generic receiver")
        extended[name]=line
        rows=list(blocks[v])
        rows[color]=(*rows[color],name)
        blocks[v]=tuple(rows)
        blocks[name]=((v,),)
        edges.add(edge(v,name))
    record=literal(extended,edges,blocks)
    for index,((v,_),position) in enumerate(by_color.items()):
        mark="".join(edge(v,f"W{index}"))
        if record["points"][mark]!=list(map(str,position)):
            raise ValueError("the literal drawing moved a prescribed port")
    return record,read_back(record)


def certificate_frames(red,blue):
    labels={chr(66+i):v for i,v in enumerate(red)}
    forward={v:key for key,v in labels.items()}
    name="".join(forward[v] for v in blue)
    key="A"+min(name,name[::-1])
    certificate=Path(__file__).with_name("port-residual-witnesses.txt")
    for row in certificate.read_text().splitlines():
        code,*witnesses=row.split()
        if code==key:
            break
    else:
        raise ValueError(f"no saved order certificate for {key}")
    protected={red[0],red[-1],blue[0],blue[-1]}
    expected=set(red)
    marks=path_marks((red,),(blue,))
    frames={}
    for first,second in zip(witnesses[::2],witnesses[1::2],strict=True):
        left,right=(tuple(labels[v] for v in order) for order in (first,second))
        if (any(len(order)!=len(expected) or set(order)!=expected for order in (left,right))
                or not compare_orders(left,right,marks)):
            raise ValueError(f"invalid saved order certificate for {key}")
        frames[tuple(v for v in left if v in protected)]=left,right
    return frames,key


def port_fixture(red, blue, root, tables):
    reduced_red,reduced_blue,trace=shorten_closed(red,blue,root)
    reduced_red,reduced_blue=open_at(reduced_red,root),open_at(reduced_blue,root)
    red,blue=open_at(red,root),open_at(blue,root)
    ports=(red[0],red[-1],blue[0],blue[-1])
    if len(reduced_red)<=9:
        frames=projection_orders(reduced_red,False,reduced_blue,set(ports))
    else:
        frames,_=certificate_frames(reduced_red,reduced_blue)
    cases={}
    for name,points in {
        "alternating": ((0,0),(5,4),(5,0),(1,3)),
        "adjacent": ((0,0),(5,0),(5,4),(1,3)),
        "interior": ((0,0),(2,1),(6,0),(1,5)),
    }.items():
        target=dict(zip(ports,points,strict=True))
        selected=compatible_projection(target,frames)
        if selected is None:
            raise ValueError("a generic prescribed port fixture missed all projection orders")
        first,second,direction=selected
        first,second=lift_orders(first,second,trace,tables)
        if not compare_orders(first,second,path_marks((red,),(blue,))):
            raise ValueError("a restored pair failed the original signed comparisons")
        walks=((red,False),(blue,False))
        by_color={(v,c):target[v] for c,walk in enumerate((red,blue)) for v in (walk[0],walk[-1])}
        lines=generic_port_lines(target,projected_lines(target,first,second,direction),
                                  lambda values: exact_path_ports(values,walks,by_color))
        exact_path_ports(lines,walks,by_color)
        drawing,checks=literal_port_drawing(lines,walks,by_color)
        cases[name]={"ports":target,"orders":["".join(first),"".join(second)],
                     "lines":{v:list(map(str,line)) for v,line in lines.items()},
                     "literal_pairs":checks,"drawing":drawing}
    return {"input_supports":len(red),"remaining_supports":len(reduced_red),
            "shortenings":dict(Counter(move.kind for move in trace)),"cases":cases}


def random_controls(tables):
    rng=random.Random(2026120602)
    stats={}
    for n in (12,25,60,120):
        red=tuple(f"v{i}" for i in range(n))
        red_edges=pairs(red)
        residual=[]
        kinds=Counter()
        for _ in range(32):
            blue=list(red)
            while True:
                rng.shuffle(blue)
                if not pairs(blue)&red_edges:
                    break
            root=red[rng.randrange(n)]
            rr,bb,moves=shorten_closed(red,blue,root)
            residual.append(len(rr)-1)
            kinds.update(m.kind for m in moves)
            if len(rr)<=10:
                ro,bo=open_at(rr,root),open_at(bb,root)
                example=next(iter(projection_orders(ro,False,bo,{ro[0],ro[-1],bo[0],bo[-1]}).values()))
                orders=lift_orders(*example,moves,tables)
                if not compare_orders(*orders,path_marks((open_at(red,root),),(open_at(blue,root),))):
                    raise ValueError("a random shortened order failed restoration")
        stats[n]={"largest_remaining_open_supports":max(residual),"sizes":dict(Counter(residual)),
                  "shortenings":dict(kinds)}
    return stats


def projective_control():
    red,blue="ABCD","CADB"
    points={"A":(0,0),"B":(2,2),"C":(0,1),"D":(1,0)}
    frames=projection_orders(red,False,blue,set(red))
    if {"".join(order) for order in frames}!={"ACBD","CDAB","DBCA","BADC"}:
        raise ValueError("the four-support compatible orders changed")
    if compatible_projection(points,frames) is not None:
        raise ValueError("the projective control acquired a permitted projection")
    method,initial=four_port_lines(points)
    if method!="ACBD":
        raise ValueError("the compatible projective frame was missed")
    walks=((red,False),(blue,False))
    by_color={(v,c):points[v] for c,walk in enumerate((red,blue)) for v in (walk[0],walk[-1])}
    lines=generic_port_lines(points,initial)
    drawing,checks=literal_port_drawing(lines,walks,by_color)
    return {"ports":points,"projection_order_exists":False,"projective_frame":method,
            "literal_pairs":checks,"drawing":drawing}


def fixed_outside_fixture(red,blue,tables,root=None):
    """Return a pair of spanning paths through four ports on two fixed lines."""
    if root is None:
        frames,witness_label=certificate_frames(red,blue)
        trace=[]
    else:
        rr,bb,trace=shorten_closed(red,blue,root)
        rr,bb=open_at(rr,root),open_at(bb,root)
        ends={rr[0],rr[-1],bb[0],bb[-1]}
        if len(rr)<=9:
            frames=projection_orders(rr,False,bb,ends)
            witness_label="".join(bb)
        else:
            frames,witness_label=certificate_frames(rr,bb)
        red="".join(open_at(tuple(red),root))
        blue="".join(open_at(tuple(blue),root))
    outside_walks=("RTUSVW","TVUW")
    blocks,edges=contact_carrier((red+"R",blue+"S",*outside_walks))
    result=short_cycle_decision(blocks,edges,max_length=13 if root is None else None)
    if not result["realizable"] or set(result["deletions"][0][1])!=set(red):
        raise ValueError("the pure-quartic test did not use the certified return")
    retained_blocks,retained_edges=blocks_from_walks(tuple((w,True) for w in outside_walks))
    retained=prior["clustered"](retained_blocks,retained_edges,F(1,64))
    fixed={v:tuple(map(F,line)) for v,line in retained["support_lines"].items()}
    hits=verify_intersections(fixed)
    target={}
    owners={}
    for walk,receiver in ((red,"R"),(blue,"S")):
        a,b,c=fixed[receiver]
        lo=min(p[0] for p in hits[receiver].values())-F(2)
        for v in (walk[0],walk[-1]):
            for k in range(1,90):
                x=lo+F(k,100)
                point=(x,(-a*x-c)/b)
                if point in target.values() or any(x*u+point[1]*w+t==0 for name,(u,w,t) in fixed.items()
                                                  if name!=receiver):
                    continue
                if any(signed_area(p,q,point)==0 for p,q in combinations(target.values(),2)):
                    continue
                if len(target)==3:
                    old=tuple(target.values())
                    parallel=any(signed_area((0,0),(point[0]-p[0],point[1]-p[1]),
                                              (s[0]-r[0],s[1]-r[1]))==0
                                 for i,p in enumerate(old) for r,s in (old[:i]+old[i+1:],))
                    if parallel:
                        continue
                target[v]=point
                owners[v]=receiver
                break
            else:
                raise ValueError("receiver has no generic point in the trial grid")
    first,second,direction=compatible_projection(target,frames)
    first,second=lift_orders(first,second,trace,tables)
    if not compare_orders(first,second,path_marks((red,),(blue,))):
        raise ValueError("bad residual witness")
    def check_blocks(values):
        if not prior["orders_valid"](values,edges,blocks):
            raise ValueError("a perturbation changed the block separation")

    initial=projected_lines(target,first,second,direction)
    check_blocks(initial|fixed)
    lines=generic_port_lines(target,initial,check_blocks,fixed=fixed)
    drawing=literal(lines,edges,blocks)
    for a,b in retained_edges:
        if drawing["points"][a+b]!=retained["drawing"]["points"][a+b]:
            raise ValueError("a fixed outside contact moved")
    for v,point in target.items():
        if drawing["points"]["".join(edge(v,owners[v]))]!=list(map(str,point)):
            raise ValueError("a certified pure-quartic port moved")
    result={"certificate_label":witness_label,"decision":result,"old_drawing":retained["drawing"],
            "orders":["".join(first),"".join(second)],"drawing":drawing,"literal_pairs":read_back(drawing)}
    if root is not None:
        deleted=edge(red[0],red[1])
        mixed_edges=edges-{deleted}
        mixed_rows={v:tuple(tuple(w for w in group if edge(v,w)!=deleted) for group in rows)
                    for v,rows in blocks.items()}
        mixed=short_cycle_decision(mixed_rows,mixed_edges,max_length=None)
        if not mixed["realizable"]:
            raise ValueError("the distinct-component algorithm rejected its positive mixed control")
        result.update({"unbounded_path_supports":len(red),"reduced_path_supports":len(rr),
                       "mixed_degree_control":mixed,
                       "mixed_literal_pairs":read_back(literal(lines,mixed_edges,mixed_rows))})
    return result


def long_odd_square():
    labels="ABCDEFGHIJKLMNOPQRS"
    blocks,edges=contact_carrier((labels,labels[::2]+labels[1::2]))
    result=short_cycle_decision(blocks,edges,max_length=None)
    if result["realizable"] or set(result["obstruction"])!=set(labels):
        raise ValueError("the unbounded test missed the odd square component")
    return result


def crossed_receiver_fixture(red,blue,root,tables):
    rr,bb,trace=shorten_closed(red,blue,root)
    rr,bb=open_at(rr,root),open_at(bb,root)
    ends={rr[0],rr[-1],bb[0],bb[-1]}
    frames=projection_orders(rr,False,bb,ends)
    red,blue=open_at(tuple(red),root),open_at(tuple(blue),root)
    walks=((red,False),(blue,False))
    fixed={"Z":(1,0,0)}
    out={}
    for indices in ((0,-1),(-1,0)):
        group_a=(red[0],blue[indices[0]])
        group_b=(red[-1],blue[indices[1]])
        blocks,edges=blocks_from_walks(walks)
        for color,path in enumerate((red,blue)):
            for v in (path[0],path[-1]):
                rows=list(blocks[v])
                rows[color]=(*rows[color],"Z")
                blocks[v]=tuple(rows)
                edges.add(edge(v,"Z"))
        blocks["Z"]=(group_a,group_b)
        first,second=next(witness for order,witness in sorted(frames.items())
                          if set(order[:2]) in (set(group_a),set(group_b)))
        first,second=lift_orders(first,second,trace,tables)
        selected=tuple(v for v in first if v in ends)
        target=dict(zip(selected,((0,-7),(0,-3),(0,1),(0,9)),strict=True))

        def check(values):
            if not prior["orders_valid"](values,edges,blocks):
                raise ValueError("the collinear ports failed block separation")
            hits=verify_intersections(values)
            if any(hits[a][b][0]<=0 for a,b in pairs(red,False)) or any(
                    hits[a][b][0]>=0 for a,b in pairs(blue,False)):
                raise ValueError("the receiving line failed to separate the internal colors")

        initial=projected_lines(target,first,second,(0,1))
        lines=generic_port_lines(target,initial,check,fixed=fixed)
        drawing=literal(lines,edges,blocks)
        for v,point in target.items():
            if drawing["points"]["".join(edge(v,"Z"))]!=list(map(str,point)):
                raise ValueError("a collinear port moved")
        out["".join(group_a)]={"receiver_blocks":[group_a,group_b],"port_order":selected,
                               "reduced_path_supports":len(rr),"drawing":drawing,
                               "literal_pairs":read_back(drawing)}
    return out


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--lean-table",action="store_true")
    args=parser.parse_args()
    tables=local_certificates()
    if args.lean_table:
        for kind,(labels,*_) in TEMPLATES.items():
            print(kind)
            for first,second in tables[kind].values():
                print('  ("'+''.join(str(labels.index(v)) for v in first)+'", "'+
                      ''.join(str(labels.index(v)) for v in second)+'"),')
        return
    red,blue=mixed_example(28)
    odd="ABCDEFGHIJKLMNOPQRSTUVWXY"
    exact={"mixed_terminal":port_fixture(red,blue,red[0],tables),
           "odd_square_cut":port_fixture(odd,odd[::2]+odd[1::2],odd[0],tables)}
    for blue in ("ADFCELNKMBHJGI","AGIFHCEBDPNQOKMJL"):
        red="".join(chr(65+i) for i in range(len(blue)))
        protected={"A",red[1],red[-1],blue[1],blue[-1]}
        if next_move(red,blue,protected,allow_triple=False) is not None:
            raise ValueError("the older rules should stop on this control")
        if (move:=next_move(red,blue,protected)) is None or move.kind!="triple":
            raise ValueError("the three-vertex shortening was missed")
        exact[f"triple_{len(blue)-1}"]=port_fixture(red,blue,"A",tables)
    print(json.dumps({"template_counts":{kind:len(table) for kind,table in tables.items()},
                      "fixed_ports":exact,"random_controls":random_controls(tables),
                      "projective_control":projective_control(),
                      "bounded_class_fixed_outside":fixed_outside_fixture("BCDEFGHIJKLM","CEBDKMJLGIFH",tables),
                      "unbounded_fixed_outside":fixed_outside_fixture(*mixed_example(28),tables,root="a"),
                      "unbounded_odd_square":long_odd_square(),
                      "crossed_collinear_receivers":crossed_receiver_fixture(*mixed_example(28),"a",tables)},
                     indent=2,sort_keys=True))


if __name__=="__main__":
    main()
