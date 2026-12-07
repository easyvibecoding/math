"""Replay fixed-guide private cycles and check all literal point-segment pairs."""

from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE / "cyclic-interfaces-replay.py"))
C, G, T = (R[name] for name in ("C", "G", "T"))
CYCLES = runpy.run_path(str(HERE / "private-cycles.py"))
PATHS = runpy.run_path(str(HERE / "common-private-blocks.py"))
TREES = runpy.run_path(str(HERE / "private-tree-layout.py"))


def profile_for_cycle(specification):
    n = len(specification)
    free_names = sorted({name for switched, a, b in specification
                         for name in (a, b) if name is not None})
    ids = {name:i for i,name in enumerate(free_names,n)}
    profile = {}
    free_rows = defaultdict(list)
    for i,(switched,a,b) in enumerate(specification):
        prev,following = (i-1)%n,(i+1)%n
        current = {name:ids[name] for name in (a,b) if name is not None}
        for v in current.values():
            free_rows[v].append(i)
        if switched:
            left = (prev,) + ((current[a],) if a is not None else ())
            right = (following,) + ((current[b],) if b is not None else ())
        else:
            left,right = (prev,following),tuple(current.values())
        assert left and right and all(len(block)<=2 for block in (left,right))
        assert len(left)+len(right)>=3 and not set(left)&set(right)
        profile[i] = (left,right)
    assert all(len(row)<=4 for row in free_rows.values())
    return profile | {v:(tuple(row),) for v,row in sorted(free_rows.items())}


def replay(specification, geometry):
    profile = profile_for_cycle(specification)
    free = list(profile)[len(specification):]
    if geometry=="parabolic":
        fixed = {v:(F(i),F(-1),F(i*i+1)) for i,v in enumerate(free,1)}
    elif geometry=="squeezed":
        # Use small angle separation for most lines and include a vertical line.
        fixed = {v:(F(i-1,1_000_000),F(-i),F(i*i+1))
                 for i,v in enumerate(free)}
        if len(fixed)>=2:
            first,second = free[:2]
            fixed[first],fixed[second] = (F(1),F(0),F(0)),(F(0),F(1),F(-2))
    else:
        raise ValueError(geometry)
    assert G["generic"](fixed)
    lines,methods = CYCLES["private_max_two"](profile,fixed,T,
        TREES["insert_private_trees"],PATHS["insert_same_block"])
    assert G["generic"](lines)
    assert all(lines[u]==v for u,v in fixed.items())
    return {
        "blocks":profile,
        "fixed":free,
        "supports_by_equation":{v:[str(x) for x in line] for v,line in sorted(lines.items())},
        "methods":methods,
        **C["literal"](profile,lines),
    }


def run():
    def s(a,b):
        return (True,a,b)

    def o(a,b=None):
        return (False,a,b)

    cases = {
        "no_switch": [o("a","b"),o("c"),o("b","a"),o("d"),o("a","e")],
        "one_switch": [s("a","b"),o("a","c"),o("d"),o("a","c")],
        "two_switches_disjoint": [s("a","b"),o("d"),s("c","d"),o("b","e"),o("a")],
        "two_switches_disjoint_coincident_anchor": [s("a","b"),s("b","d"),o("b","e"),o("a")],
        "two_switches_both_shared": [s("a","b"),s("a","b"),o("a","c"),o("b")],
        "two_switches_one_shared": [s("a","x"),o("x","a"),o("a"),s("b","x"),o("x","b"),o("b")],
        "two_switches_one_shared_mark": [s("a","x"),s("b","x"),o("x","b"),o("x","b"),o("a")],
        "two_switches_missing_receivers": [s("a",None),s(None,"b"),o("a","b"),o("c")],
        "three_switches_right_common": [s("a","x"),s("b","x"),s("c","x"),o("x","d")],
        "three_switches_mixed": [s("x","a"),s("b","x"),s("x","c"),o("x","d")],
        "three_switches_two_labels_constant": [s("a","b"),s("a","b"),s("a","b")],
        "four_switches_two_labels_mixed": [s("a","b"),s("b","a"),s("a","b"),s("b","a")],
        "four_switches_missing_receivers": [s(None,"a"),s("c","b"),s("a",None),s("c","b")],
        "six_switches_repeated_runs": [s("a","b"),s("a","b"),s("b","c"),s("a","d"),s("e","d"),s("c","a")],
    }
    cases = {f"{name}-{kind}":replay(rows,kind)
             for name,rows in cases.items() for kind in ("parabolic","squeezed")}
    return {"cases":cases,"exact_literal_pairs":sum(row["literal_pairs"] for row in cases.values())}


if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
