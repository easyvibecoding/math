"""Construct and replay compatible orders for spanning cycles and paths."""

from collections import Counter
from itertools import permutations
import json
from string import ascii_letters

from seven_cycle_replay import compatible_second_order, pairs
from six_cycle_replay import blocks_from_walks, contact_carrier, edge, prior, read_back, short_cycle_decision


def compare_orders(first,second,marks):
    a={v:i for i,v in enumerate(first)}
    b={v:i for i,v in enumerate(second)}
    return (set(a)==set(b) and len(a)==len(first)==len(second)
            and all(((a[u]<a[v])==(b[u]<b[v]))==(c==0) for (u,v),c in marks.items()))


def restore_vertex(first,second,vertex,blue,neighbors):
    """Find two prefixes whose symmetric difference is the blue neighborhood."""
    left=[v for v in first if v in neighbors]
    right=[v for v in second if v in neighbors]
    for i in range(len(left)+1):
        for j in range(len(right)+1):
            if set(left[:i])^set(right[:j])==blue:
                a=first.index(left[i-1])+1 if i else 0
                b=second.index(right[j-1])+1 if j else 0
                return first[:a]+(vertex,)+first[a:],second[:b]+(vertex,)+second[b:]
    raise ValueError("no prefixes satisfy the signed insertion")


def restore_two_ends(first,second,v,w,q,r):
    """Replace a concordant edge qr by concordant q-v-w-r and discordant q-w, v-r."""
    if first.index(q)>first.index(r):
        v,w,q,r=w,v,r,q
    a=first.index(q)+1
    b=second.index(q)
    c=second.index(r)+1
    return first[:a]+(w,v)+first[a:],second[:b]+(w,)+second[b:c]+(v,)+second[c:]


def shortcut_edges(cycle):
    return {v:edge(cycle[i-1],cycle[(i+1)%len(cycle)]) for i,v in enumerate(cycle)}


def is_odd_square(red,blue):
    if len(red)%2==0:
        return False
    return (set(shortcut_edges(red).values())==pairs(blue)
            or set(shortcut_edges(blue).values())==pairs(red))


def mixed_terminal(red,blue,red_blocked,marks):
    """Realize alternating groups of two red-blocked and two blue-blocked supports."""
    n=len(red)
    if n%4 or not 0<len(red_blocked)<n:
        raise ValueError("the terminal has no mixed packet decomposition")
    start=next(i for i,v in enumerate(red) if v not in red_blocked and red[(i+1)%n] in red_blocked)
    row=red[start:]+red[:start]
    packets=[row[i:i+4] for i in range(0,n,4)]
    if not all(a in red_blocked and b in red_blocked and u not in red_blocked and j not in red_blocked
               for u,a,b,j in packets):
        raise ValueError("the terminal does not alternate in pairs")
    x,y,upper={},{},{}
    forced=set()
    for i,(u,a,b,j) in enumerate(packets):
        sign=1 if i==0 else -1
        t=-8*i
        x.update({u:t-sign,a:t-2*sign,b:t+2*sign,j:t+sign})
        y.update({a:-t-2*sign,b:-t+2*sign})
        upper.update({u:sign>0,j:sign<0})
        forced.update((edge(b,u),edge(u,j),edge(j,a)))
    blue_edges=pairs(blue)
    remaining=blue_edges-forced
    if not forced<=blue_edges or Counter(v for row in remaining for v in row)!=dict.fromkeys(red_blocked,1):
        raise ValueError("the terminal blue edges do not have the claimed matching")
    for i,(_,_,_,j) in enumerate(packets):
        next_u=packets[(i+1)%len(packets)][0]
        for k,v in enumerate(sorted((j,next_u),key=x.__getitem__)):
            y[v]=(1 if upper[v] else -1)*(4*n)+2*i+k
    first=tuple(sorted(red,key=x.__getitem__))
    second=tuple(sorted(red,key=y.__getitem__))
    if len(set(x.values()))!=n or len(set(y.values()))!=n or not compare_orders(first,second,marks):
        raise ValueError("the terminal placement missed a required comparison")
    return first,second


def cycle_orders(red,blue):
    """Solve an edge-disjoint pair of spanning cycles, keeping a shortening trace."""
    red,blue=tuple(red),tuple(blue)
    if len(red)!=len(blue) or len(red)!=len(set(red)) or set(red)!=set(blue) or len(red)<5:
        raise ValueError("expected two simple spanning cycles")
    if pairs(red)&pairs(blue):
        raise ValueError("cycle edges must be disjoint")
    original=dict.fromkeys(pairs(red),0)|dict.fromkeys(pairs(blue),1)
    if is_odd_square(red,blue):
        return None,[("odd cycle square",red)]
    removed=[]
    trace=[]
    while len(red)>6:
        red_edges,blue_edges=pairs(red),pairs(blue)
        red_skip,blue_skip=shortcut_edges(red),shortcut_edges(blue)
        candidates=[v for v in red if red_skip[v] not in blue_edges and blue_skip[v] not in red_edges]
        if not candidates:
            break
        for v in candidates:
            reduced=tuple(x for x in red if x!=v),tuple(x for x in blue if x!=v)
            if not is_odd_square(*reduced):
                break
        else:
            raise ValueError("no shortening avoided the shorter odd square")
        negative={x for x in blue_skip[v]}
        neighbors=negative|set(red_skip[v])
        removed.append((v,negative,neighbors))
        trace.append(("shortcut",v,len(red),candidates.index(v)))
        red,blue=reduced
    marks=dict.fromkeys(pairs(red),0)|dict.fromkeys(pairs(blue),1)
    if len(red)==6:
        for first in permutations(red):
            second=compatible_second_order(first,marks)
            if second:
                break
        else:
            raise ValueError("a six-support base failed to separate")
        trace.append(("six-support base",red))
    else:
        blue_edges=pairs(blue)
        blocked={v for v,e in shortcut_edges(red).items() if e in blue_edges}
        first,second=mixed_terminal(red,blue,blocked,marks)
        trace.append(("mixed terminal",red))
    for v,negative,neighbors in reversed(removed):
        first,second=restore_vertex(first,second,v,negative,neighbors)
    if not compare_orders(first,second,original):
        raise ValueError("the lifted order pair missed an original comparison")
    return (first,second),trace


def exact_case(red,blue):
    orders,trace=cycle_orders(red,blue)
    result={"red":red,"blue":blue,"trace":trace,"orders":orders}
    if orders:
        blocks,edges=contact_carrier((red,blue))
        _,_,marks,*_=prior["bundles"](blocks,edges)
        full=prior["realize_separated_orders"](*orders,marks,edges,blocks)
        result["point_segment_pairs"]=read_back(full)
        result["drawing"]=full
    return result


def opened_square_orders(red,closing):
    skips=shortcut_edges(red)
    center=next(i for i,v in enumerate(red) if skips[v]==closing)
    row=red[center:]+red[:center]
    n=len(row)
    y={v:(i+1 if i%2 else -i) for i,v in enumerate(row)}
    y[row[2]]=1
    y[row[n-2]]=-1
    first=tuple(sorted(row[2::2],key=y.__getitem__,reverse=True))+(row[0],)+tuple(
        sorted(row[1::2],key=y.__getitem__,reverse=True))
    return first,tuple(sorted(row,key=y.__getitem__))


def cycle_path_orders(red,blue):
    red,blue=tuple(red),tuple(blue)
    original=dict.fromkeys(pairs(red),0)|dict.fromkeys(pairs(blue,False),1)
    log=[]
    trace=[]
    while len(red)>6:
        red_edges,blue_edges=pairs(red),pairs(blue,False)
        red_skip=shortcut_edges(red)
        a,b=blue[0],blue[-1]
        if (v:=next((u for u in (a,b) if red_skip[u] not in blue_edges),None)) is not None:
            other=blue[1] if v==a else blue[-2]
            log.append((v,{other},set(red_skip[v])|{other}))
            trace.append(("one end",v))
        elif edge(a,b) in red_edges:
            q=next(v for v in red_skip[a] if v!=b)
            r=next(v for v in red_skip[b] if v!=a)
            log.append((a,b,q,r))
            trace.append(("adjacent ends",a,b))
            red=tuple(v for v in red if v not in (a,b))
            blue=blue[1:-1]
            continue
        elif is_odd_square(red,blue):
            first,second=opened_square_orders(red,edge(a,b))
            trace.append(("opened square",red))
            break
        else:
            (first,second),steps=cycle_orders(red,blue)
            trace.append(("close path",steps))
            break
        red=tuple(u for u in red if u!=v)
        blue=tuple(u for u in blue if u!=v)
    else:
        marks=dict.fromkeys(pairs(red),0)|dict.fromkeys(pairs(blue,False),1)
        for first in permutations(red):
            second=compatible_second_order(first,marks)
            if second:
                break
        else:
            raise ValueError("a cycle and path base failed to separate")
        trace.append(("small base",red))
    for entry in reversed(log):
        if len(entry)==3:
            first,second=restore_vertex(first,second,*entry)
            continue
        first,second=restore_two_ends(first,second,*entry)
    if not compare_orders(first,second,original):
        raise ValueError("a cycle and path lost a required comparison")
    return (first,second),trace


def exact_path_case(red,blue):
    orders,trace=cycle_path_orders(red,blue)
    blocks,edges=blocks_from_walks(((red,True),(blue,False)))
    _,_,marks,*_=prior["bundles"](blocks,edges)
    full=prior["realize_separated_orders"](*orders,marks,edges,blocks)
    return {"red":red,"blue":blue,"orders":orders,"trace":trace,
            "point_segment_pairs":read_back(full),"drawing":full}


def path_pair_orders(red,blue):
    red,blue=tuple(red),tuple(blue)
    original=dict.fromkeys(pairs(red,False),0)|dict.fromkeys(pairs(blue,False),1)
    log=[]
    trace=[]
    while len(red)>5:
        shared={red[0],red[-1]}&{blue[0],blue[-1]}
        red_edges,blue_edges=pairs(red,False),pairs(blue,False)
        if shared:
            v=min(shared)
            red_neighbor=red[1] if v==red[0] else red[-2]
            blue_neighbor=blue[1] if v==blue[0] else blue[-2]
            log.append((v,{blue_neighbor},{red_neighbor,blue_neighbor}))
            trace.append(("common end",v))
        elif edge(red[0],red[-1]) not in blue_edges:
            (first,second),steps=cycle_path_orders(red,blue)
            trace.append(("close red",steps))
            break
        elif edge(blue[0],blue[-1]) not in red_edges:
            (first,second),steps=cycle_path_orders(blue,red)
            second=second[::-1]
            trace.append(("close blue",steps))
            break
        else:
            a,b=red[0],red[-1]
            blue_skip=shortcut_edges(blue)
            if (v:=next((u for u in (a,b) if blue_skip[u] not in red_edges),None)) is not None:
                red_neighbor=red[1] if v==a else red[-2]
                log.append((v,set(blue_skip[v]),{red_neighbor}|set(blue_skip[v])))
                trace.append(("one end with shortcut",v))
            else:
                log.append((a,b,red[-2],red[1]))
                trace.append(("two ends with shortcut",a,b))
                red=red[1:-1]
                blue=tuple(u for u in blue if u not in (a,b))
                continue
        red=tuple(u for u in red if u!=v)
        blue=tuple(u for u in blue if u!=v)
    else:
        marks=dict.fromkeys(pairs(red,False),0)|dict.fromkeys(pairs(blue,False),1)
        for first in permutations(red):
            second=compatible_second_order(first,marks)
            if second:
                break
        else:
            raise ValueError("a pair of short paths failed to separate")
        trace.append(("small path pair",red))
    for entry in reversed(log):
        if len(entry)==3:
            first,second=restore_vertex(first,second,*entry)
        else:
            first,second=restore_two_ends(first,second[::-1],*entry)
            second=second[::-1]
    if not compare_orders(first,second,original):
        raise ValueError("a pair of paths lost a required comparison")
    return (first,second),trace


def exact_path_pair(red,blue):
    orders,trace=path_pair_orders(red,blue)
    blocks,edges=blocks_from_walks(((red,False),(blue,False)))
    _,_,marks,*_=prior["bundles"](blocks,edges)
    full=prior["realize_separated_orders"](*orders,marks,edges,blocks)
    return {"red":red,"blue":blue,"orders":orders,"trace":trace,
            "point_segment_pairs":read_back(full),"drawing":full}


def two_path_ends_example(size):
    red=ascii_letters[:6]
    blue=next("".join(row) for row in permutations(red)
              if len({red[0],red[-1],row[0],row[-1]})==4 and not pairs(red,False)&pairs(row,False)
              and edge(row[0],row[-1]) in pairs(red,False) and edge(red[0],red[-1]) in pairs(row,False))
    for i in range(6,size,2):
        v,w=ascii_letters[i:i+2]
        a,b=red[0],red[-1]
        if blue.index(a)>blue.index(b):
            blue=blue[::-1]
        j=blue.index(a)+1
        blue=blue[:j]+v+w+blue[j:]
        red=w+red+v
    return red,blue


def adjacent_end_example(size):
    red=ascii_letters[:6]
    blue=next("".join(r) for r in permutations(red)
              if edge(r[0],r[-1]) in pairs(red) and not pairs(r,False)&pairs(red))
    for i in range(6,size,2):
        a,b=blue[0],blue[-1]
        v,w=ascii_letters[i:i+2]
        if red[(red.index(a)+1)%len(red)]!=b:
            red=red[::-1]
        a_index=red.index(a)+1
        red=red[:a_index]+v+w+red[a_index:]
        blue=w+blue+v
    return red,blue


def mixed_example(size):
    red=ascii_letters[:size]
    packets=[red[i:i+4] for i in range(0,size,4)]
    blue="".join((b+u+j+a)[::(-1 if i%3==0 else 1)]
                 for i,(u,a,b,j) in enumerate(packets[::2]+packets[1::2][::-1]))
    return red,blue


def near_odd_square(size,center):
    old=ascii_letters[:size-1]
    red=old[0]+"*"+old[1:]
    blue=list(old[::2]+old[1::2])
    first=blue.index(old[center-1])
    if blue[(first+1)%len(blue)]!=old[center+1]:
        raise ValueError("the chosen split is not an old distance-two edge")
    blue.insert(first+1,"*")
    return red[1:]+red[:1],"".join(blue)


def shortcut_controls():
    tested=0
    for positive in range(3):
        for negative in range(3):
            labels=ascii_letters[:positive+negative]
            blue=set(labels[positive:])
            orders=list(permutations(labels))
            marks=dict.fromkeys(pairs(labels[:positive],False),0)|dict.fromkeys(pairs(labels[positive:],False),1)
            for first in orders:
                for second in orders:
                    if compare_orders(first,second,marks):
                        pair=restore_vertex(first,second,"*",blue,set(labels))
                        star={edge("*",v):int(v in blue) for v in labels}
                        if not compare_orders(*pair,marks|star):
                            raise ValueError("an admissible prefix state failed to lift")
                        tested+=1
    return tested


def closed_controls():
    results={}
    for size in range(5,10):
        red=ascii_letters[:size]
        counts=Counter()
        for row in permutations(red[1:]):
            if row>=row[::-1]:
                continue
            blue=red[0]+"".join(row)
            if pairs(red)&pairs(blue):
                continue
            solution,trace=cycle_orders(red,blue)
            counts["positive" if solution else "odd square"]+=1
            counts["mixed terminal visits"]+=trace[-1][0]=="mixed terminal"
            counts["rejected first shortening"]+=any(t[0]=="shortcut" and t[3]>0 for t in trace)
        results[size]=counts
    expected=[(0,1),(3,0),(21,2),(177,0),(1551,2)]
    if [(results[n]["positive"],results[n]["odd square"]) for n in range(5,10)]!=expected:
        raise ValueError("a labelled profile count changed")
    return results


def path_controls():
    results={"cycle_and_path":{},"two_paths":{}}
    for size in range(5,9):
        red=ascii_letters[:size]
        cycles,paths=Counter(),Counter()
        for row in permutations(red):
            if row>=row[::-1] or pairs(red,False)&pairs(row,False):
                continue
            _,trace=path_pair_orders(red,row)
            paths[trace[0][0]]+=1
            if not pairs(red)&pairs(row,False):
                _,trace=cycle_path_orders(red,row)
                cycles[trace[0][0]]+=1
        results["cycle_and_path"][size]=cycles
        results["two_paths"][size]=paths
    if [sum(results["cycle_and_path"][n].values()) for n in range(5,9)]!=[5,30,231,1960]:
        raise ValueError("a cycle-path profile count changed")
    if [sum(results["two_paths"][n].values()) for n in range(5,8)]!=[7,45,323]:
        raise ValueError("a path-pair profile count changed")
    return results


def short_decision_controls():
    odd=ascii_letters[:9]
    even=ascii_letters[:10]
    negative=short_cycle_decision(*contact_carrier((odd,odd[::2]+odd[1::2])),max_length=10)
    positive=short_cycle_decision(*contact_carrier((even,"".join(even[(3*i)%10] for i in range(10)))),
                                   max_length=10)
    if negative["realizable"] or not positive["realizable"]:
        raise ValueError("the ten-step decision missed a closed-pair control")
    return {"nine_support_odd_cycle_square":negative,"ten_support_closed_pair":positive}


def protected_terminal_example():
    red,blue=mixed_example(28)
    removed=red[0]
    a=blue.index(removed)
    red,blue=red[1:],blue[a+1:]+blue[:a]
    ports={red[0],red[-1],blue[0],blue[-1]}
    if len(ports)!=4:
        raise ValueError("the terminal path pair needs four distinct ports")
    red_skip,blue_skip=shortcut_edges(red),shortcut_edges(blue)
    red_edges,blue_edges=pairs(red,False),pairs(blue,False)
    candidates=[v for v in red if v not in ports and red_skip[v] not in blue_edges
                and blue_skip[v] not in red_edges]
    if candidates:
        raise ValueError("the protected terminal unexpectedly shortens")
    return {"ports":sorted(ports),"internal_shortcuts":candidates,"example":exact_path_pair(red,blue)}


def main():
    mixed=[exact_case(*mixed_example(size)) for size in (8,16,28)]
    near=[exact_case(*near_odd_square(size,center)) for size,center in ((8,3),(12,4),(24,7))]
    if not all(r["trace"][0][0]=="mixed terminal" for r in mixed):
        raise ValueError("a terminal control admitted shortening")
    if not all(r["trace"][0][0]=="shortcut" and r["trace"][0][3]>0 for r in near):
        raise ValueError("a near-square control did not require an alternative vertex")
    opened=[]
    for size in (7,11,21):
        red=ascii_letters[:size]
        opened.append(exact_path_case(red,red[1::2]+red[0::2]))
    adjacent=exact_path_case(*adjacent_end_example(22))
    if not all(r["trace"][0][0]=="opened square" for r in opened) or adjacent["trace"][0][0]!="adjacent ends":
        raise ValueError("a cycle-path control missed its designated case")
    path_pair=exact_path_pair(*two_path_ends_example(20))
    if path_pair["trace"][0][0]!="two ends with shortcut":
        raise ValueError("the path-pair control missed its two-end shortcut")
    print(json.dumps({"shortcut_states":shortcut_controls(),"closed_profiles":closed_controls(),
                      "mixed_terminal_examples":mixed,"alternative_shortening_examples":near,
                      "path_profiles":path_controls(),"opened_square_examples":opened,
                      "adjacent_end_example":adjacent,"paired_path_end_example":path_pair,
                      "short_decision_controls":short_decision_controls(),
                      "protected_terminal":protected_terminal_example()},
                     sort_keys=True,indent=2))


if __name__=="__main__":
    main()
