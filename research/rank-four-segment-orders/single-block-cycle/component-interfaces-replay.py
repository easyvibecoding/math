"""Rational controls for simultaneous probe states and the shared-line restriction."""

from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json
import runpy

T = runpy.run_path(str(Path(__file__).with_name("two-line-return.py")))
CIRCLE, G = T["CIRCLE"], T["G"]
meet, anchor, sense = T["meet"], T["anchor"], T["sense"]


def matching_controls():
    profiles = (
        ((0,10,1,2,11,3,4,10,5,6,11,7,8,9,12,13,14,15),
         ((0,1),(2,3),(4,5),(6,7),(8,12),(13,15)),(4,3)),
        ((0,20,1,2,21,3,4,5,20,6,7,8,21,9,10,11,12,13,14,15),
         ((0,1),(2,3),(4,6),(5,7),(8,10),(13,15)),(2,1)),
        ((0,20,1,21,7,2,21,3,4,20,5,6,8,9),
         ((0,1),(2,3),(4,8),(5,9)),(2,0)),
    )
    results = []
    for word,pairs,expected in profiles:
        rows = T["profile_of_word"](word)
        lines, stats = T["matching_layout"](rows,pairs)
        assert (stats["middle_returns"],stats["between_removed_poles"])==expected
        pair_points = {u:meet(lines,*pair) for pair in pairs for u in pair}
        all_frames = {u:{s:anchor(rows,lines,u,p,s) for s in (-1,1)}
                      for u,p in pair_points.items()}
        assignments = 0
        for signs in product((-1,1),repeat=len(pair_points)):
            frames = {u:all_frames[u][s] for u,s in zip(pair_points,signs,strict=True)}
            assert T["validate_anchors"](rows,lines,frames)
            assert all(sense(frames[u],pair_points[u])==s
                       for u,s in zip(pair_points,signs,strict=True))
            assignments += 1
        results.append({"cycle":word,"unmarked_pairs":pairs,**stats,
                        "joint_assignments":assignments,**CIRCLE["literal"](rows,lines)})
    return results


def multi_profile(words):
    groups = {}
    for word in words:
        for u,columns in T["profile_of_word"](word).items():
            groups.setdefault(u,[]).extend(r for r in columns if r)
    return {u:tuple(rows)+((),)*(2-len(rows)) for u,rows in sorted(groups.items())}


def edge_set(profile):
    return {tuple(sorted((u,v))) for u,rows in profile.items() for row in rows for v in row}


def induced(profile, edges, participants):
    return {u:tuple(tuple(v for v in row if tuple(sorted((u,v))) in edges) for row in rows)
            for u,rows in profile.items() if u in participants}


def pieces(profile):
    owner = {(u,v):(u,j) for u,rows in profile.items() for j,row in enumerate(rows) for v in row}
    graph = {loc:set() for loc in owner.values()}
    for (u,v),row in owner.items():
        graph[row].add(owner[v,u])
    components = list(CIRCLE["components"](graph))
    shared = {u for u in profile if sum(any(x==u for x,_ in c) for c in components)>1}
    edges = edge_set(profile)
    skeleton = {e for e in edges if set(e)<=shared}
    remaining = []
    for component in components:
        used = set(component)
        contacts = {e for e in edges-skeleton if owner[e] in used}
        support = {u for e in contacts for u in e}
        active = sorted(support&shared)
        if contacts:
            remaining.append((contacts,support,active))
    return shared,skeleton,remaining


def attach_to_skeleton(profile, fixed):
    shared,skeleton,remaining = pieces(profile)
    assert set(fixed)==shared and G["generic"](fixed)
    core = induced(profile,skeleton,shared)
    avoid = {u:[meet(fixed,u,v) for v in fixed if v!=u] for u in fixed}
    fixed_frames = {u:anchor(core,fixed,u,T["foot"](l),avoid=avoid[u])
                    for u,l in fixed.items()}
    assert T["validate_anchors"](core,fixed,fixed_frames)
    lines = dict(fixed)
    interactions = []
    for edges,support,active in remaining:
        local_rows = induced(profile,edges,support)
        assert len(active)<=2
        if len(active)==2:
            local,_ = T["matching_layout"](local_rows,(active,))
            q,p = meet(local,*active),meet(fixed,*active)
            local_frames = {u:anchor(local_rows,local,u,q,sense(fixed_frames[u],p)) for u in active}
        else:
            local,_ = CIRCLE["circular_layout"](local_rows)
            local_frames = {u:anchor(local_rows,local,u,T["foot"](local[u])) for u in active}
        interactions.append(len(active))
        assembled = induced(profile,skeleton|edges,lines.keys()|support)
        lines = T["glue"](assembled,lines,local,fixed_frames,local_frames,active)
        skeleton |= edges
    assert set(lines)==set(profile) and T["validate_anchors"](profile,lines,fixed_frames)
    assert all(lines[u]==fixed[u] for u in fixed)
    return CIRCLE["literal"](profile,lines)|{"active_counts":sorted(interactions),
                                            "fixed_supports":len(fixed)}


def skeleton_controls():
    fixed = {0:(F(1),F(0),F(0)),1:(F(0),F(1),F(0)),2:(F(1),F(1),F(-1))}
    ring = multi_profile(((0,1,3,4),(1,2,5,6),(2,0,7,8)))
    branch = multi_profile(((0,1,2,3,4,5),(0,6,7),(1,8,9),(2,10,11),(12,13,14)))
    data = {key:attach_to_skeleton(rows,fixed) for key,rows in (("cycle",ring),("branch",branch))}
    assert data["cycle"]["active_counts"]==[2,2,2]
    assert data["branch"]["active_counts"]==[0,1,1,1,2]
    # The sharp three-support counterexample from the paper has an
    # entirely drawable skeleton. Its private component has three ports.
    negative = multi_profile(((0,1,2),(0,3,4,1,3,2,4)))
    shared,skeleton,remaining = pieces(negative)
    assert shared==set(fixed) and skeleton==set(combinations(fixed,2))
    assert len(remaining)==1 and remaining[0][2]==[0,1,2]
    data["three_active_control"] = {"skeleton_supports":sorted(shared),
                                    "private_piece_active":remaining[0][2]}
    return data


if __name__=="__main__":
    print(json.dumps({"matching":matching_controls(),"skeleton":skeleton_controls()},
                     indent=2,sort_keys=True))
