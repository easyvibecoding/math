"""Exact determinant-sign refutations with independent six-line controls."""

from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import argparse
import json
import runpy

HERE = Path(__file__).resolve().parent
ORDERS = runpy.run_path(str(HERE.parent / "five_lines.py"))


def xor(*forms):
    mask = constant = 0
    for left, right in forms:
        mask ^= left
        constant ^= right
    return mask, constant


def equations(profile):
    n = len(profile)
    columns = {x: i for i, x in enumerate(combinations(range(n+1), 3))}
    separator = {v: (1 << (len(columns)+v), 0) for v in range(n)}

    def chi(*labels):
        inversions = sum(a > b for a, b in combinations(labels, 2)) % 2
        return 1 << columns[tuple(sorted(labels))], inversions

    comparisons = [((v, a, b), xor(chi(v,a,b), chi(n,v,a), chi(n,v,b), separator[v]))
                   for v, row in enumerate(profile) if len(row) == 2
                   for a, b in product(*row)]
    plucker = []
    for v in range(n+1):
        for a,b,c,d in combinations((i for i in range(n+1) if i != v), 4):
            p = xor(chi(v,a,b), chi(v,c,d))
            q = xor(chi(v,a,c), chi(v,b,d), (0,1))
            r = xor(chi(v,a,d), chi(v,b,c))
            plucker.append(((v,a,b,c,d), (xor(p,q), xor(p,r))))
    return comparisons, plucker


class BinaryRows:
    def __init__(self, pivots=None):
        self.pivots = {} if pivots is None else pivots

    def reduce(self, form, used=0):
        mask, offset = form
        for i in sorted(self.pivots, reverse=True):
            if mask >> i & 1:
                row, rhs, proof = self.pivots[i]
                mask ^= row
                offset ^= rhs
                used ^= proof
        return (mask, offset), used

    def add(self, form, value=0, used=0):
        (row, rhs), proof = self.reduce(xor(form, (0,value)), used)
        if not row:
            return not rhs, proof
        self.pivots[row.bit_length()-1] = (row, rhs, proof)
        return True, proof

    def copy(self):
        return BinaryRows(dict(self.pivots))


def parity(comparisons):
    system = BinaryRows()
    for i, (_, expr) in enumerate(comparisons):
        consistent, proof = system.add(expr, used=1 << i)
        if not consistent:
            selection = [j for j in range(len(comparisons)) if proof >> j & 1]
            assert xor(*(comparisons[j][1] for j in selection)) == (0, 1)
            return None, [comparisons[j][0] for j in selection]
    return system, None


def clause_state(system, clause):
    return tuple(system.reduce(expr)[0] for expr in clause)


def enforced(left, right):
    if left == (0,0):
        return 1
    if right == (0,0) or left == right:
        return 0
    return None


def find_refutation(system, plucker):
    units = []
    while True:
        branch = None
        for i, (_, clause) in enumerate(plucker):
            left, right = clause_state(system, clause)
            if (0, 1) in (left, right) or left == (right[0], 1 ^ right[1]):
                continue
            if left == right == (0, 0):
                return {"units": units, "contradiction": i}
            unit = enforced(left, right)
            if unit is not None:
                assert system.add(clause[unit], 1)[0]
                units.append((i, unit))
                break
            length = left[0].bit_count() + right[0].bit_count()
            if branch is None or length < branch[0]:
                branch = length, i
        else:
            break
    if branch is None:
        return None
    _, i = branch
    left = plucker[i][1][0]
    children = []
    for value in (0, 1):
        child = system.copy()
        assert child.add(left, value)[0]
        result = find_refutation(child, plucker)
        if result is None:
            return None
        children.append(result)
    return {"units": units, "branch": i, "children": children}


def check_refutation(system, plucker, certificate):
    """Verify the logged clauses and exhaustive two-way choices."""
    for index, side in certificate["units"]:
        _, clause = plucker[index]
        left, right = clause_state(system, clause)
        assert enforced(left, right) == side
        assert (0, 1) not in (left, right)
        assert system.add(clause[side], 1)[0]
    if "contradiction" in certificate:
        assert clause_state(system, plucker[certificate["contradiction"]][1]) == ((0,0), (0,0))
        return 1
    index = certificate["branch"]
    left = plucker[index][1][0]
    assert system.reduce(left)[0][0] and len(certificate["children"]) == 2
    count = 1
    for value, child_proof in enumerate(certificate["children"]):
        child = system.copy()
        assert child.add(left, value)[0]
        count += check_refutation(child, plucker, child_proof)
    return count


def profiles(neighbors):
    return sorted(product(*(ORDERS["all_splits"](row) for row in neighbors)))


def cycle_squares():
    cases = {}
    for n in range(5, 32):
        profile = [(((v-1)%n, (v+1)%n), ((v-2)%n, (v+2)%n)) for v in range(n)]
        comparisons, _ = equations(profile)
        index = dict(comparisons)
        chosen = [(v, (v+sign)%n, (v+2*sign)%n) for v in range(n) for sign in (-1,1)]
        relation = xor(*(index[entry] for entry in chosen))
        assert relation == (0, n%2)
        _, proof = parity(comparisons)
        assert bool(proof) == bool(n%2)
        cases[n] = {"explicit_certificate_length": len(chosen) if n%2 else 0}
    return cases


def five_controls():
    fixed = ORDERS["rational_catalogue"](5)
    expected, _ = ORDERS["wiring_orders"](5)
    assert expected == set(fixed)
    labeled = ORDERS["labelled_catalogue"](fixed)
    feasible = {tuple(ORDERS["split"](row[:2], row[2:]) for row in order) for order in labeled}
    sizes, representative = Counter(), None
    for profile in profiles([[j for j in range(5) if i != j] for i in range(5)]):
        _, proof = parity(equations(profile)[0])
        assert (profile in feasible) == (proof is None)
        if proof:
            sizes[len(proof)] += 1
            if representative is None:
                representative = {"profile": profile, "certificate": proof}
    assert len(feasible) == 147 and sum(sizes.values()) == 96
    return {"rational_yes": len(feasible), "parity_no": sum(sizes.values()),
            "certificate_sizes": dict(sizes), "representative": representative}


def matchings(vertices):
    if not vertices:
        yield ()
        return
    a, *tail = vertices
    for b in tail:
        for rest in matchings([i for i in tail if i != b]):
            yield ((a,b), *rest)


def matching_automorphisms():
    for groups in permutations(range(3)):
        for flips in product(range(2), repeat=3):
            yield tuple(2*groups[i//2] + (i%2 ^ flips[i//2]) for i in range(6))


def relabel_blocks(blocks, ident):
    split = ORDERS["split"]
    moved = tuple(split([ident[j] for j in a], [ident[j] for j in b]) for a,b in blocks)
    return ORDERS["relabel"](moved, ident)


def relative_blocks(order, mate):
    split = ORDERS["split"]
    filtered = [tuple(j for j in row if j != mate[i]) for i,row in enumerate(order)]
    return tuple(split(row[:2], row[2:]) for row in filtered)


def six_wiring_profiles():
    fixed, sweeps = ORDERS["wiring_orders"](6)
    assert len(fixed) == 908 and sweeps == 292864
    classical = []
    for pairs in matchings(list(range(6))):
        identification = dict((v,i) for i,v in enumerate(v for pair in pairs for v in pair))
        ident = tuple(identification[i] for i in range(6))
        mate = tuple(ident.index(ident[i]^1) for i in range(6))
        classical.append((mate, ident))
    roots = {relabel_blocks(relative_blocks(order, mate), ident)
             for order in fixed for mate,ident in classical}
    return {relabel_blocks(profile, ident) for ident in matching_automorphisms() for profile in roots}


def six_rational_profiles():
    data = json.loads((HERE / "octahedral-witnesses.json").read_text())
    assert len(data) == 31
    roots = []
    for row in data:
        order = ORDERS["line_orders"](row["slopes"], row["intercepts"])
        assert order is not None
        roots.append(relative_blocks(order, tuple(i^1 for i in range(6))))
    return {relabel_blocks(profile, ident)
            for ident in matching_automorphisms() for profile in roots}


def six_controls():
    allowed = six_wiring_profiles()
    assert allowed == six_rational_profiles()
    neighbors = [[j for j in range(6) if j not in (i, i^1)] for i in range(6)]
    negative, branches, rejected = [], [], 0
    for profile in profiles(neighbors):
        base, plucker = equations(profile)
        system, proof = parity(base)
        if proof:
            assert profile not in allowed
            rejected += 1
        elif profile not in allowed:
            certificate = find_refutation(system.copy(), plucker)
            assert certificate is not None
            size = check_refutation(system.copy(), plucker, certificate)
            branches.append(size)
            negative.append({"profile": profile, "decision_nodes": size,
                             "refutation": certificate})
    assert len(allowed) == 595 and rejected == 116 and len(negative) == 18
    return {"rational_yes": len(allowed), "parity_no": rejected,
            "plucker_no_after_parity": len(negative),
            "largest_refutation_tree": max(branches), "refutations": negative}


def classify(profile):
    if not isinstance(profile, (tuple, list)) or any(
        not isinstance(row, (tuple, list)) or any(not isinstance(b, (tuple, list)) for b in row)
        for row in profile
    ):
        raise ValueError("a carrier is an array of marked-block arrays")
    n = len(profile)
    adjacency = []
    for v, blocks in enumerate(profile):
        if len(blocks) > 2 or (len(blocks) == 2 and any(not 1 <= len(b) <= 2 for b in blocks)):
            raise ValueError("a split support needs two blocks with at most two contacts each")
        neighbors = [w for b in blocks for w in b]
        if any(type(w) is not int or w == v or not 0 <= w < n for w in neighbors):
            raise ValueError("invalid neighboring support")
        if len(neighbors) > 4 or len(set(neighbors)) != len(neighbors):
            raise ValueError("invalid marked degree or repeated contact")
        adjacency.append(set(neighbors))
    if any(v not in adjacency[w] for v, neighbors in enumerate(adjacency) for w in neighbors):
        raise ValueError("every marked contact must appear on both supports")
    base, plucker = equations(profile)
    system, proof = parity(base)
    if proof:
        return {"supports": n, "status": "nonrealizable", "parity_certificate": proof}
    certificate = find_refutation(system.copy(), plucker)
    if certificate:
        size = check_refutation(system.copy(), plucker, certificate)
        return {"supports": n, "status": "nonrealizable", "plucker_certificate": certificate,
                "decision_nodes": size}
    return {"supports": n, "status": "realizable" if n <= 8 else "sign_compatible"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--carrier", type=Path,
                        help="check a JSON array of one or two marked blocks per support")
    args = parser.parse_args()
    if args.carrier:
        report = classify(json.loads(args.carrier.read_text()))
    else:
        report = {"complete_five_supports": five_controls(), "odd_square_controls": cycle_squares(),
                  "octahedral_six_supports": six_controls()}
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
