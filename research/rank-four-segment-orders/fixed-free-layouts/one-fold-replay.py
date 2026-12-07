"""Restore the block order at the only folded private support of degree three."""

from fractions import Fraction as F
from itertools import combinations, count
from pathlib import Path
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
U = runpy.run_path(str(HERE/"unfolded-fixed-free.py"))
G,D = U["G"],U["D"]
CUBIC = runpy.run_path(str(HERE/"cubic-folds-replay.py"))
plus,scaled,meeting,dot = (U[v] for v in ("plus","scaled","meeting","dot"))


def solve_unbundled_fold(profile,fixed,z):
    active,blocks,_,_ = G["block_components"](profile)
    assert [u for u in active if blocks[u,0]==blocks[u,1]]==[z]
    return CUBIC["draw_clean_cubic_folds"](profile,fixed)


def restore_fold_after_bundle():
    sys.path.insert(0,str(HERE.parent/"clustered-blocks"))
    from six_cycle_replay import four_port_lines, generic_port_lines
    sys.path.pop(0)
    words = ("Z P A B Q Z R","F B P Q A G","J R K")
    profile = D["profile_from_paths"]([tuple(w.split()) for w in words],set("FGJK"))
    fixed = G["parabola_lines"]("FGJKZ")
    pending,state = solve_unbundled_fold(profile,fixed,"Z")
    assert pending is None and set(state["core"])==set("PABQ")
    plan = U["recognize"](profile,CUBIC["relax_cubic_folds"])
    assert plan["realizable"] and len(plan["return_stack"])==1
    assert set(plan["return_stack"][0])==set("PABQ")
    reduced = {u:tuple(row for block in blocks if (row:=tuple(v for v in block if v not in "PABQ")))
               for u,blocks in profile.items() if u not in "PABQ"}
    reduced["Z"] = (("R",),)
    old,_ = U["extend_clean_parts"](reduced,fixed)
    p = meeting(old,"R","Z")
    u,v,_ = old["Z"]
    ports = {}

    def free_of_other_lines(at, receiver):
        return all(label==receiver or dot(row,at) for label,row in old.items())

    for label,sign in (("A",-1),("D",1)):
        for j in count(1):
            point = plus(p,scaled(sign*j,(v,-u)))
            if free_of_other_lines(point,"Z"):
                ports[label] = point
                break
    for label,receiver in (("B","G"),("C","F")):
        anchor = G["distinct_anchor"]((receiver,),old)
        u,v,_ = old[receiver]
        for j in count():
            point = plus(anchor,scaled(j,(v,-u)))
            if (free_of_other_lines(point,receiver)
                    and all(G["signed_area"](point,x,y) for x,y in combinations(ports.values(),2))):
                ports[label] = point
                break
    names = dict(zip("ABCD","PABQ",strict=True))
    method,initial = four_port_lines(ports)
    initial = {names[v]:row for v,row in initial.items()}
    renamed = {names[v]:p for v,p in ports.items()}

    def keep(drawing):
        if not G["orders_valid"](profile,drawing):
            raise ValueError("a returning port left its required block")

    drawn = generic_port_lines(renamed,initial,check=keep,fixed=old)
    assert all(drawn[u]==row for u,row in old.items())
    for u,v in (("P","Z"),("Q","Z"),("A","G"),("B","F")):
        assert meeting(drawn,u,v)==renamed[u]
    return {"profile":profile,"fixed":old,"lines":drawn,
            "restored":sorted(names.values()),"port_template":method,
            **G["literal"](profile,drawn)}


def replay():
    # Each tuple is a list of block paths before temporarily freeing Z.
    cases = {
        "distinct_guides":(["Z P A Q Z R","F P","G Q","U A V","J R K"],"FGUVJK"),
        "same_guide":(["Z P A Q Z R","P Q","F A","J R K"],"FJK"),
        "fixed_third":(["Z P A Q Z K","F P","G Q","H A"],"FGHK"),
    }
    out = {}
    for key,(source,supplements) in cases.items():
        words = [tuple(w.split()) for w in source]
        # Give a connector incident to a path endpoint a second real neighbor.
        profile = D["profile_from_paths"](words,set(supplements))
        fixed = G["parabola_lines"](sorted(supplements+"Z"))
        drawn,note = solve_unbundled_fold(profile,fixed,"Z")
        assert drawn is not None,(key,note)
        expected = "one_guide" if key=="same_guide" else "distinct_guides"
        assert note["simple"]["Z"]==expected,(key,note)
        assert all(drawn[v]==row for v,row in fixed.items()) and G["orders_valid"](profile,drawn)
        out[key] = {"profile":profile,"fixed":fixed,"lines":drawn,**G["literal"](profile,drawn),**note}
    out["fold_with_deleted_bundle"] = restore_fold_after_bundle()
    return {"cases":out,"literal_pairs":sum(r["literal_pairs"] for r in out.values())}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))
