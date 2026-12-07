"""Replay the two-support turn relay and the cycle-arm sign assignments."""

from fractions import Fraction as Q
from itertools import combinations, count, product
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
COMPARISON = runpy.run_path(str(HERE / "replay.py"))
relay = COMPARISON["relay"]
side = relay.side
GEOMETRY = runpy.run_path(str(HERE.parents[2] / "fixed-free-layouts/replay.py"))


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def sign(x):
    assert x != 0
    return 1 if x > 0 else -1


def turn(rows, points, a, b):
    def direction(v):
        return sub(points[rows[v][1][0]], points[rows[v][0][0]])
    return sign(det(direction(a), direction(b)))


def point_in(row, vertex):
    return next(i for i, block in enumerate(row) if vertex in block)


def choose_slot(rows, lines, points, v, block, accept):
    vertex, = rows[v][block]
    p = points[vertex]
    coordinate = side.axis(lines[v])
    edge = min((points[v+"0"], points[v+"1"]),
               key=lambda z: abs(z[coordinate]-p[coordinate]))
    for n in count(2):
        candidate = relay.mix(edge,p,Q(1,2**n))
        if (candidate not in points.values() and accept(candidate)
                and all(side.dot(line,candidate) for w,line in lines.items() if w!=v)):
            return candidate


def append_turn(rows, lines, points, a, b, fresh, same_slot, reverse):
    shared, = set(sum(rows[a], ())) & set(sum(rows[b], ()))
    a_slot = point_in(rows[a], shared)
    b_slot = point_in(rows[b], shared)
    assert [len(rows[a][a_slot]), len(rows[a][1-a_slot])] == [2,1]
    assert tuple(map(len,rows[b])) == (1,1)
    assert turn(rows,points,a,b) in (-1,1)

    x, y = f"x-{fresh}", f"y-{fresh}"
    points[x] = choose_slot(rows,lines,points,a,1-a_slot,lambda _:True)
    keep = b_slot if same_slot else 1-b_slot
    points[y] = choose_slot(rows,lines,points,b,keep,lambda z:
                            all(side.dot(relay.line(points[x],z),p)
                                for name,p in points.items() if name!=x))
    rows[a][1-a_slot] += (x,)
    rows[b][keep] += (y,)
    rows[fresh] = [(y,),(x,)] if reverse else [(x,),(y,)]
    lines[fresh] = relay.line(points[x],points[y])
    relay.pin_pair(rows,lines,points,fresh)
    return x,y,a_slot


def side_turn_round_trip(which):
    rows,lines,points,old = COMPARISON["load_fixture"](True,Q(0))
    ref,pivot,anchor,signal = COMPARISON["PORTS"][which]
    in_sign = sign(relay.det_side(points[pivot],points[anchor],points[signal]))
    q = "turn-input"
    points[q] = choose_slot(rows,lines,points,ref,1,lambda x:
                            all(side.dot(relay.line(x,points[signal]),p)
                                for v,p in points.items() if v!=signal))
    rows[ref][1] += (q,)
    lines["N"] = relay.line(points[q],points[signal])
    rows["N"] = [(q,),(signal,)]
    relay.pin_pair(rows,lines,points,"N")
    assert turn(rows,points,ref,"N")==in_sign
    base = relay.record_geometry(rows,points,lines,(15,8,4,7))
    COMPARISON["check_extension"](old,base)
    a,b = ref,"N"
    for i,fresh in enumerate(("C","D"),1):
        append_turn(rows,lines,points,a,b,fresh,True,False)
        a,b = b,fresh
        end = relay.record_geometry(rows,points,lines,(15+4*i,8+2*i,4,7))
        COMPARISON["check_extension"](base,end)
        base = end
    shared, = set(sum(rows[a], ())) & set(sum(rows[b], ()))
    aa,bb = point_in(rows[a],shared),point_in(rows[b],shared)
    p,t,s = "turn-pivot","turn-anchor","turn-signal"
    points[p] = choose_slot(rows,lines,points,a,1-aa,lambda _:True)
    points[t] = choose_slot(rows,lines,points,b,1-bb,lambda x:
                             all(side.dot(relay.line(points[p],x),y)
                                 for v,y in points.items() if v!=p))
    lines["P"] = relay.line(points[p],points[t])
    rows["P"] = [(p,),(t,)]
    relay.pin_pair(rows,lines,points,"P")
    points[s] = choose_slot(rows,lines,points,b,bb,lambda _:True)
    rows[a][1-aa] += (p,)
    rows[b][1-bb] += (t,)
    rows[b][bb] += (s,)
    relay.empty_port(rows,"P",p,t,s)
    measured = sign(relay.det_side(points[p],points[t],points[s]))
    assert measured == (-1)**(aa+bb)*turn(rows,points,a,b)
    final = relay.record_geometry(rows,points,lines,(28,14,4,8))
    COMPARISON["check_extension"](base,final)
    return {"input_sign":in_sign,"output_sign":measured,"layout":final}


def wire_control(a_slot, b_slot, variations):
    points = {"q":(Q(0),Q(0)), "a-prev":(Q(2*a_slot-1),Q(0)),
              "a-other":(Q(3-6*a_slot),Q(0)), "b-other":(Q(0),Q(3-6*b_slot))}
    rows = {"A":[("q","a-prev"),("a-other",)], "B":[("q",),("b-other",)]}
    if a_slot:
        rows["A"].reverse()
    if b_slot:
        rows["B"].reverse()
    lines = {v:relay.line(points[base],points["q"])
             for v,base in (("A","a-other"),("B","b-other"))}
    for v in lines:
        relay.pin_pair(rows,lines,points,v)
    a,b = "A","B"
    results = [turn(rows,points,a,b)]
    diagram = relay.record_geometry(rows,points,lines,(8,4,4,3))
    checks = 8*4
    for i,(copy_slot,reverse) in enumerate(variations,1):
        old = diagram
        fresh = chr(ord("B")+i)
        _, _, slot = append_turn(rows,lines,points,a,b,fresh,copy_slot,reverse)
        a,b = b,fresh
        value = turn(rows,points,a,b)
        assert value == (-1)**(slot+reverse)*results[-1]
        results.append(value)
        diagram = relay.record_geometry(rows,points,lines,(8+4*i,4+2*i,4,3))
        COMPARISON["check_extension"](old,diagram)
        checks += (8+4*i)*(4+2*i)
    return {"input_blocks":[a_slot,b_slot],"stages":variations,"signs":results,
            "literal_pairs":checks,"layout":diagram}


def directed_turns(points):
    values = (det(sub(points[i],points[i-1]),sub(points[(i+1)%len(points)],points[i]))
              for i in range(len(points)))
    return tuple((x>0)-(x<0) for x in values)


def core(points):
    return {i:relay.line(points[i-1],points[i]) for i in range(len(points))}


def chord_works(points, chord, blocks):
    if chord is None:
        return True
    lines = core(points)
    a,b = chord
    if not det(sub(points[a], points[a-1]), sub(points[b], points[b-1])):
        return False
    p = side.crossing(lines,a,b)
    for v,block in zip(chord,blocks,strict=True):
        dim = side.axis(lines[v])
        t = (p[dim]-points[v-1][dim])/(points[v][dim]-points[v-1][dim])
        if not (t < 1 if block==0 else t > 0):
            return False
    return True


def generic_polygon(points, chord=None, blocks=()):
    points = tuple(tuple(map(Q,p)) for p in points)
    wanted = directed_turns(points)
    assert all(wanted) and chord_works(points,chord,blocks)
    n = len(points)
    standard = {i:(Q(i),Q(-1),Q(i*i)) for i in range(n)}
    generic = tuple(side.crossing(standard,i,(i+1)%n) for i in range(n))
    for step in count():
        t = Q(0) if step==0 else Q(1,2**step)
        candidate = tuple(relay.mix(a,b,t) for a,b in zip(points,generic,strict=True))
        if (len(set(candidate))==n and GEOMETRY["generic"](core(candidate))
                and directed_turns(candidate)==wanted and chord_works(candidate,chord,blocks)):
            return candidate


def polygon_for_signs(n, targets):
    wanted = dict(targets)
    negative = sum(w==-1 for w in wanted.values())
    reflect = negative>len(wanted)-negative
    convex_sign = -1 if reflect else 1
    convex = [i for i in range(n) if wanted.get(i,convex_sign)==convex_sign]
    assert len(convex)>=3
    corners = {v:(Q(i),Q(i*i)) for i,v in enumerate(convex)}
    for step in count(2):
        points = dict(corners)
        size = Q(1,2**step)
        for a,b in zip(convex,convex[1:]+convex[:1],strict=True):
            distance = (b-a)%n
            dx,dy = sub(corners[b],corners[a])
            for k in range(1,distance):
                t = Q(k,distance)
                x,y = relay.mix(corners[a],corners[b],t)
                deviation = size*t*(1-t)
                points[(a+k)%n] = x-deviation*dy,y+deviation*dx
        polygon = tuple((x,-y if reflect else y) for x,y in (points[i] for i in range(n)))
        turns = directed_turns(polygon)
        if all(turns) and all(turns[i]==s for i,s in wanted.items()):
            return generic_polygon(polygon)


def label(i):
    return chr(ord("A")+i)


def chord_records(chord, blocks, extra):
    first = [(chord, blocks, "cut")] if chord is not None else []
    return first + [((a,b), (i,j), f"cut{k}") for k,(a,b,i,j) in enumerate(extra, 1)]


def cycle_rows(n, arms, owners, chord=None, blocks=(), extra_chords=()):
    rows = {label(i):[(f"c{(i-1)%n}",),(f"c{i}",)] for i in range(n)}
    for endpoints, slots, mark in chord_records(chord, blocks, extra_chords):
        for v,k in zip(endpoints,slots,strict=True):
            rows[label(v)][k] += (mark,)
    for i,owner in zip(arms,owners,strict=True):
        a,b = label(i),label((i+1)%n)
        rows[a][0] += (f"p{i}",)
        rows[b][1] += (f"a{i}",)
        rows[(a,b)[owner]][1-owner] += (f"s{i}",)
        rows[label(n+i)] = [(f"p{i}",),(f"a{i}",)]
    return rows


def attach_arms(corners, arms, owners, chord=None, blocks=(), extra_chords=()):
    n = len(corners)
    rows = cycle_rows(n,arms,owners,chord,blocks,extra_chords)
    assert all(len(part)<=2 for row in rows.values() for part in row)
    lines = {label(i):line for i,line in core(corners).items()}
    points = {f"c{i}":p for i,p in enumerate(corners)}
    records = chord_records(chord, blocks, extra_chords)
    for endpoints, _, mark in records:
        points[mark] = side.crossing(lines,*map(label,endpoints))
    assert len(set(points.values()))==len(points)

    def place(v, which, accept):
        line = label(v)
        p,q = corners[v-1],corners[v]
        if which:
            p,q = q,p
        dim = side.axis(lines[line])
        for k in count(2):
            x = relay.mix(p,q,Q(1,2**k))
            if (x not in points.values() and accept(x)
                    and all(side.dot(line2,x)!=0 for w,line2 in lines.items() if w!=line)
                    and all((x[dim]-points[s][dim])*(q[dim]-p[dim])<0
                            for s in rows[line][1-which] if s in points)):
                return x

    for i,owner in zip(arms,owners,strict=True):
        p,a,s = (f"{c}{i}" for c in "pas")
        j = (i+1)%n
        points[p] = place(i,0,lambda _:True)
        points[a] = place(j,1,lambda x:all(side.dot(relay.line(points[p],x),y)
                                          for v,y in points.items() if v!=p))
        lines[label(n+i)] = relay.line(points[p],points[a])
        points[s] = place((i,j)[owner],1-owner,lambda _:True)
        assert sign(relay.det_side(points[p],points[a],points[s])) == -directed_turns(corners)[i]
    for v in rows:
        relay.pin_pair(rows,lines,points,v)
    for i in arms:
        relay.empty_port(rows,label(n+i),f"p{i}",f"a{i}",f"s{i}")
    return relay.record_geometry(rows,points,lines,
                                 (3*n+5*len(arms)+len(records),2*(n+len(arms)),4,len(arms)))


def chord_cases():
    database = json.loads((HERE/"turn-chord-witnesses.json").read_text())
    n, arms = 6, 3
    keys = {}
    for chord, slots, seats, turns, points in database:
        key = tuple(map(tuple,(chord,slots,seats,turns)))
        assert key not in keys
        keys[key] = points
    used = set()
    counts = {}
    for chord,slots,seats in product(((0,2),(0,3)),product((0,1),repeat=2),combinations(range(n),arms)):
        for owners in product((0,1),repeat=arms):
            rows = cycle_rows(n,seats,owners,chord,slots)
            if any(len(part)>2 for row in rows.values() for part in row):
                continue
            for turns in product((-1,1),repeat=arms):
                key = chord,slots,seats,turns
                corners = generic_polygon(keys[key],chord,slots)
                assert tuple(directed_turns(corners)[i] for i in seats)==turns
                layout = attach_arms(corners,seats,owners,chord,slots)
                used.add(key)
                case = str(chord)
                x,y = counts.get(case,(0,0))
                counts[case] = x+1,y+layout["point_count"]*layout["segment_count"]
    assert used==set(keys)
    return {"distinct_rational_cores":len(keys),"layouts_and_literal_pairs":counts}


def replay():
    wires = [wire_control(a,b,((True,False),(False,False),(True,True),(False,True)))
             for a,b in product((0,1),repeat=2)]
    arms,owners,n = (0,1,3),(0,1,0),5
    cycles = []
    for labels in product((-1,1),repeat=len(arms)):
        turns = [(i,-s) for i,s in zip(arms,labels,strict=True)]
        layout = attach_arms(polygon_for_signs(n,turns),arms,owners)
        cycles.append({"signs":labels,"layout":layout})
    triangle = attach_arms(polygon_for_signs(3,[]),(0,1),(0,1))
    collinear = {"q":0,"a-prev":-1,"a-other":-4,"b-other":4,
                 "A0":-2,"A1":-3,"B0":1,"B1":2}
    flat = relay.record_geometry({"A":[("q","a-prev"),("a-other",)],
                                 "B":[("q",),("b-other",)]},
                                {v:(Q(x),Q(0)) for v,x in collinear.items()},
                                {"A":(Q(0),Q(1),Q(0)),"B":(Q(0),Q(1),Q(0))},(8,4,4,3))
    return {"wire":wires,"independent_cycle_ports":cycles,
            "two_triangle_ports":triangle,"one_chord_cases":chord_cases(),
            "side_turn_round_trip":[side_turn_round_trip(i) for i in (0,1)],
            "collinear_input_without_relay":flat}


if __name__=="__main__":
    print(json.dumps(replay(),default=str,indent=2,sort_keys=True))
