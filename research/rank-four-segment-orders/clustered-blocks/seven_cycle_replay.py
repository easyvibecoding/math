"""Finite certificates for six-support returns and isolated heptagon profiles."""

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise, permutations
import json

from six_cycle_replay import (contact_carrier, exact_path_ports, generic_port_lines, pairs, prior, projected_lines,
                              separated_orders, short_cycle_decision, strict_point, sweep_orders)


compatible_second_order=prior["compatible_second_order"]


def projection_orders(red,red_closed,blue,port_labels):
    colors=dict.fromkeys(pairs(red,red_closed),0)|dict.fromkeys(pairs(blue,False),1)
    projected={}
    for order in permutations(red):
        second=compatible_second_order(order,colors)
        if second:
            projection=tuple(v for v in order if v in port_labels)
            projected.setdefault(projection,(order,second))
    return projected


def compatible_projection(target, orders):
    for frame,(first,second) in sorted(orders.items()):
        direction=strict_point(tuple((F(0),target[b][0]-target[a][0],target[b][1]-target[a][1])
                                     for a,b in pairwise(frame)))
        if direction is not None:
            return first,second,direction
    return None


def six_support_cases():
    red="ABCDEF"
    records={}
    for red_closed in (False,True):
        assert_outer={"BDFACE":{"A":(0,0),"B":(0,1),"E":(1,1),"F":(1,0)},
                      "CFBEAD":{"A":(0,0),"C":(1,1),"D":(0,1),"F":(1,0)}}
        out={}
        by_kind=Counter()
        for row in permutations(red):
            blue="".join(row)
            if row>=row[::-1] or pairs(red,red_closed)&pairs(blue,False):
                continue
            ports=set(blue[::5]) if red_closed else set(red[::5]+blue[::5])
            if not red_closed and len(ports)<4:
                by_kind["shared endpoint"]+=1
                continue
            frames=projection_orders(red,red_closed,blue,ports)
            if not frames:
                raise ValueError("the six-support profile needs a separating order")
            controls={}
            if not red_closed:
                checked=0
                for start in permutations(sorted(ports)):
                    for sweep in sweep_orders(start,simultaneous=False):
                        if not any(order in frames for order in sweep):
                            raise ValueError("a simple four-point sweep escaped the projection table")
                        checked+=1
                if checked!=384:
                    raise ValueError("incomplete simple four-point sweep enumeration")
                controls["simple_sweeps"]=checked
                with_ties=sum(not any(order in frames for order in sweep) for start in permutations(sorted(ports))
                              for sweep in sweep_orders(start))
                controls["missed_sweeps_with_ties"]=with_ties
                if with_ties:
                    square=assert_outer[blue]
                    if compatible_projection(square,frames) is not None:
                        raise ValueError("the tied square has an admissible projection")
                    controls["square_without_recipe"]=square
            by_kind["certified projection"]+=1
            controls["admissible_port_orders"]=len(frames)
            controls["sample_rank_pair"]=["".join(w) for w in next(iter(frames.values()))]
            target=dict(zip(sorted(ports),((0,0),(3,1),(0,4),(5,0))))
            chosen=compatible_projection(target,frames)
            if chosen is None:
                raise ValueError("the fixed generic port control has no projection")
            first,second,axis=chosen
            line_equations=projected_lines(target,first,second,axis)
            walks=((red,red_closed),(blue,False))
            ports_by_color={(v,color):target[v] for color,(walk,closed) in enumerate(walks)
                            if not closed for v in (walk[0],walk[-1])}
            line_equations=generic_port_lines(target,line_equations,
                                               lambda values: exact_path_ports(values,walks,ports_by_color))
            controls["fixed_port_example"]={"ports":target,
                "orders":["".join(first),"".join(second)],
                "coefficients":{v:list(map(str,line)) for v,line in line_equations.items()}}
            out[blue]=controls
        if by_kind!=({"certified projection":30} if red_closed else
                     {"certified projection":23,"shared endpoint":22}):
            raise ValueError("incomplete enumeration of the six-support color profiles")
        if not red_closed and {a for a,r in out.items() if r["missed_sweeps_with_ties"]}!=set(assert_outer):
            raise ValueError("the tied projection controls changed")
        records["cycle_path" if red_closed else "two_paths"]={"counts":by_kind,"profiles":out}
    return records


def heptagon_cases():
    red="ABCDEFG"
    out={}
    for row in permutations(red[1:]):
        blue="A"+"".join(row)
        if row>=row[::-1] or pairs(red,True)&pairs(blue,True):
            continue
        blocks,edges=contact_carrier((red,blue))
        geometry=separated_orders(blocks,edges)
        decision=short_cycle_decision(blocks,edges,max_length=7)
        skip_forward="ACEGBDF"
        skip_reverse_color="ADGCFBE"
        obstructed=blue in (skip_forward,skip_reverse_color)
        if bool(geometry["orders"])==obstructed or decision["realizable"]==obstructed:
            raise ValueError("wrong ordinary classification of the isolated heptagons")
        out[blue]={"separating_orders":geometry["orders"],"tested_orders":geometry["attempts"],
                   "literal_pairs":geometry.get("point_segment_pairs",0),"decision":decision}
    if len(out)!=23:
        raise ValueError("incomplete enumeration of disjoint heptagon profiles")
    return out


def main():
    print(json.dumps({"six_support_returns":six_support_cases(),"heptagons":heptagon_cases()},
                     sort_keys=True,indent=2))


if __name__=="__main__":
    main()
