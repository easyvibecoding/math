"""Cross-check the core census by explicit vertex extension and nauty labelg.

Only the isomorphism labelling is delegated to nauty in this enumerator.
The independent geng-based replay is in check.py.
"""
import argparse
import json
from pathlib import Path
import subprocess

from check import graph6, is_core, require

HERE = Path(__file__).resolve().parent


def encode(g):
    n = len(g)
    bits = [a in g[b] for b in range(n) for a in range(b)]
    bits += [False] * (-len(bits) % 6)
    out = [chr(n + 63)]
    for i in range(0, len(bits), 6):
        v = sum( int(set_bit) << (5 - j) for j, set_bit in enumerate(bits[i:i+6]))
        out.append(chr(v + 63))
    return ''.join(out)


def labels(labelg, codes):
    proc = subprocess.run([labelg, '-q', '-g'], input=''.join(g + '\n' for g in codes),
                          capture_output=True, text=True, check=True)
    return proc.stdout.splitlines()


def neighbour_choices(g, minimum):
    """Neighbours are a clique in the compatibility graph of old vertices."""
    n = len(g)
    if min(map(len, g)) + 1 < minimum:
        return
    compatibility = [sum(1 << b for b in range(n) if a != b and not g[a] & g[b])
                     for a in range(n)]
    mandatory = [a for a,ns in enumerate(g) if len(ns) < minimum]
    mask = sum(1 << a for a in mandatory)
    rest = ((1 << n) - 1) ^ mask
    for a in mandatory:
        if (mask ^ (1 << a)) & ~compatibility[a]:
            return
        rest &= compatibility[a]
    def descend(chosen, candidates):
        if chosen.bit_count() >= minimum:
            yield {a for a in range(n) if chosen & (1 << a)}
        elif (chosen | candidates).bit_count() < minimum:
            return
        while candidates:
            one = candidates & -candidates
            candidates ^= one
            yield from descend(chosen | one, candidates & compatibility[one.bit_length() - 1])
    yield from descend(mask, rest)


def graph(code):
    return (frozenset(),) if code == '@' else graph6(code)


def append(g, neighbours):
    n = len(g)
    return tuple(a | {n} if i in neighbours else a for i,a in enumerate(g)) + (neighbours,)


def run(labelg):
    cert = json.loads((HERE / 'certificate.json').read_text())
    allv = {'@'}
    stages = {}
    for n in range(2, 13):
        minimum = max(0, 3 - (12 - n))
        candidates = set()
        for code in allv:
            g = graph(code)
            for neighbours in neighbour_choices(g, minimum):
                gn = append(g, neighbours)
                if n != 12 or is_core(gn):
                    candidates.add(encode(gn))
        normalize = labels(labelg, sorted(candidates))
        require(len(normalize) == len(candidates), 'a relabelled row is missing')
        allv = set(normalize)
        staged_core = {row for row in allv if is_core(graph(row))}
        target_core = {r['graph6'] for k,r in cert['cores'].items() if int(k.split('-')[0]) == n}
        require(staged_core == set(labels(labelg, sorted(target_core))), ('core mismatch', n))
        stages[n] = {'minimum_prefix_degree': minimum, 'labelled_extensions': len(candidates),
                     'representatives': len(allv), 'cores': len(staged_core)}
    return stages


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('labelg', help='labelg from nauty 2.8.8')
    print(json.dumps(run(p.parse_args().labelg), indent=2, sort_keys=True))
