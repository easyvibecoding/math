"""Cross-check the recognition entry points and the fixed small case tables."""

from itertools import combinations, product
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

from recognize import (ROOT, decide, edges_of, labeled, ordered_blocks, pair,
                       read_carrier, reduce_hypergraph, restrict)

HERE = Path(__file__).resolve().parent


def groups_for(neighbors):
    neighbors = sorted(neighbors)
    if len(neighbors)==3:
        return [ordered_blocks(((w,),tuple(v for v in neighbors if v!=w))) for w in neighbors]
    a,b,c,d = neighbors
    return [ordered_blocks(parts) for parts in (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c)))]


def catalogue_cases():
    five = runpy.run_path(str(ROOT/"five_lines.py"))
    table = five["labelled_catalogue"](five["rational_catalogue"](5))
    five_yes = {tuple(ordered_blocks((row[:2],row[2:])) for row in graph) for graph in table}
    parity = runpy.run_path(str(ROOT/"projective-chart/parity-replay.py"))
    six_yes = parity["six_wiring_profiles"]()
    fixtures = ROOT.parent/"value-ranked-extensions-2026-12-03/segments/six-line-witnesses.json"
    bank = json.loads(fixtures.read_text())
    specs = (
        (5,"K5",set(),five_yes,147),
        (6,"octahedron",{(0,1),(2,3),(4,5)},six_yes,595),
        (5,"K5-minus-edge-plus-isolate",{(0,1)},bank["K5-minus-edge-plus-isolate"],225),
        (6,"octahedron-minus-edge",{(0,1),(0,2),(2,3),(4,5)},bank["octahedron-minus-edge"],727),
    )
    result = {}
    for n,name,missing,known,expected in specs:
        options = [groups_for(w for w in range(n) if w!=v and pair(v,w) not in missing)
                   for v in range(n)]
        positive = 0
        for indices in product(range(3),repeat=n):
            key = "".join(map(str,indices))
            profile = tuple(rows[i] for rows,i in zip(options,indices,strict=True))
            feasible = decide(profile)[0]
            assert feasible == ((key if isinstance(known,dict) else profile) in known)
            # A nontrivial order permutation must preserve each individual answer.
            p = tuple((v+1)%n for v in range(n))
            assert decide(labeled(profile,p))[0] == feasible
            positive += feasible
        assert positive==expected
        result[name] = {"profiles":3**n,"affirmative":positive,"relabeled":3**n}
    return result


def from_graph(n, edges):
    return tuple(ordered_blocks((tuple(b if a==v else a for a,b in edges if v in (a,b)),))
                 for v in range(n))


def encode(profile):
    """Encode a carrier for an end-to-end hypergraph input test."""
    contact = {e:i for i,e in enumerate(edges_of(profile))}
    n = len(contact)
    edges = []
    for v,row in enumerate(profile):
        if len(row)<=1:
            points = [contact[pair(v,w)] for block in row for w in block]
            if len(points)<2:
                points.extend(range(n,n+2-len(points)))
                n = max(points)+1
            edges.append(points)
        else:
            gap = [n,n+1]
            n += 2
            for block in row:
                edges.append(gap+[contact[pair(v,w)] for w in block])
    return {"vertex_count":n,"edges":edges}


def square(n):
    return tuple(ordered_blocks((((v-1)%n,(v+1)%n),((v-2)%n,(v+2)%n))) for v in range(n))


def repeat_square(n):
    starts = {-1%n,0,1,2}
    profile = []
    for v,row in enumerate(square(n)):
        slack = {}
        if v==n-1:
            slack = {1:n}
        elif v==0:
            slack = {2:n}
        elif v==1:
            slack = {n-1:n}
        elif v==2:
            slack = {0:n}
        profile.append(ordered_blocks(tuple(slack.get(u,u) for u in block) for block in row))
    profile.append(ordered_blocks(((n-1,1),(0,2)) if n%2 else ((n-1,2),(0,1))))
    assert {u for block in profile[-1] for u in block}==starts
    return tuple(profile)


def erase(profile, contact):
    return tuple(ordered_blocks(tuple(w for w in block if pair(v,w)!=contact)
                                for block in row) for v,row in enumerate(profile))


def small_cut_pair(n, bad=False):
    bank = json.loads((HERE/"small-results.json").read_text())
    sample = next(iter(bank["nearquartic"]["K5-minus-edge-plus-isolate"]["negatives"].values()))
    base = read_carrier(sample["profile"])
    good = from_graph(5,tuple(e for e in combinations(range(5),2) if e!=(0,1)))
    profile = []
    for j,shore in enumerate(((base if bad else good),good)):
        for v,row in enumerate(shore):
            new = [tuple(w+5*j for w in block) for block in row]
            if v in (0,1):
                slot = next((i for i,block in enumerate(row) if len(block)==1),0)
                new[slot] += (v+5*(1-j),)
            profile.append(ordered_blocks(new))
    assert n==len(profile)
    return tuple(profile)


def structural_cases():
    tet = tuple(combinations(range(4),2))
    two_tet = tet + tuple((v+4,w+4) for v,w in tet)
    cut_three = from_graph(8,two_tet + tuple((v,v+4) for v in range(3)))
    cut_four = from_graph(8,two_tet + tuple((v,v+4) for v in range(4)))
    cut_repeat = from_graph(6,tet+((0,4),(1,4),(2,5),(3,5),(4,5)))
    six_core = square(7)
    seven = read_carrier(json.loads((ROOT/"laman-directions/low-private-trail/results.json").read_text())
                         ["one_private_negative"]["profile"])
    tests = {
        "tiny": (from_graph(2,((0,1),)),True),
        "cut_two_affirmative": (small_cut_pair(10),True),
        "cut_two_obstruction": (small_cut_pair(10,True),False),
        "cut_three": (cut_three,True),
        "cut_four_matching": (cut_four,True),
        "cut_four_repeated": (cut_repeat,True),
        "odd_square": (six_core,False),
        "even_square": (square(8),True),
        "square_with_erasure": (erase(six_core,(0,1)),True),
        "even_rewiring": (repeat_square(6),False),
        "odd_subdivision": (repeat_square(7),False),
        "even_rewiring_with_erasure": (erase(repeat_square(6),(0,1)),True),
        "odd_subdivision_with_erasure": (erase(repeat_square(7),(0,1)),True),
        "seven_support_obstruction": (seven,False),
    }
    result = {}
    with TemporaryDirectory() as temporary:
        work = Path(temporary)/"input.json"
        for name,(profile,expected) in tests.items():
            valid,branch = decide(profile)
            assert valid==expected,(name,valid,branch)
            hypergraph = encode(profile)
            work.write_text(json.dumps(hypergraph))
            response = subprocess.check_output(
                [sys.executable,"-B",str(HERE/"recognize.py"),str(work)],text=True)
            entry = json.loads(response)
            assert entry["realizable"]==expected,(name,entry)
            result[name] = {"direct_carrier":branch,"hypergraph_entry_point":entry}
        local_cases = {
            "overlap_cycle": {
                "vertex_count":6,"edges":[[0,1,2,3],[0,1,4,5],[2,3,4,5]],
            },
            "additional_contact_in_overlap_path": {
                "vertex_count":5,"edges":[[0,1,4],[0,1,2,3],[2,3,4]],
            },
            "multiple_contacts_between_overlap_paths": {
                "vertex_count":6,"edges":[[0,1,4],[0,1,5],[2,3,4],[2,3,5]],
            },
        }
        for reason,data in local_cases.items():
            assert reduce_hypergraph(data)==(None,reason)
            work.write_text(json.dumps(data))
            out = subprocess.check_output([sys.executable,"-B",str(HERE/"recognize.py"),str(work)],text=True)
            entry = json.loads(out)
            assert entry=={"realizable":False,"branch":reason}
            result[reason] = entry
        long_path = {"vertex_count":1101,"edges":[[i,i+1] for i in range(1100)]}
        work.write_text(json.dumps(long_path))
        out = subprocess.check_output([sys.executable,"-B",str(HERE/"recognize.py"),str(work)],text=True)
        entry = json.loads(out)
        assert entry["realizable"] is True
        result["long_contact_path"] = entry | {"segments":1100}
        invalid = {"vertex_count":4,"edges":[[0,1],[0,2],[0,3]]}
        work.write_text(json.dumps(invalid))
        finished = subprocess.run([sys.executable,"-B",str(HERE/"recognize.py"),str(work)],
                                  capture_output=True,text=True)
        assert finished.returncode==2 and "at most two" in finished.stderr
        result["invalid_point_degree"] = {"exit_code":finished.returncode}
    return result


if __name__ == "__main__":
    print(json.dumps({"small":catalogue_cases(),"structural":structural_cases()},sort_keys=True,indent=2))
