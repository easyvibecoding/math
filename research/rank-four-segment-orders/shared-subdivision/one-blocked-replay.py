"""Check the finite terminal data for the exactly-one-marked-pair family."""

from collections import Counter
from itertools import pairwise
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE / 'double-blocked-replay.py'))
edge, check_orders, small_profiles, path_edges, literal_layout = (
    prior[k] for k in ('edge','check_orders','small_profiles','path_edges','literal_layout')
)
CATALOGUE = HERE.parent / 'clustered-blocks' / 'port-residual-witnesses.txt'
WITNESSES = json.loads((HERE / 'one-blocked-orders.json').read_text())


def is_even_rewired(cycle, groups, red):
    n = len(cycle)
    if n < 6 or n % 2:
        return False
    far = {edge(v,cycle[(i+2)%n]) for i,v in enumerate(cycle)}
    for i in range(n):
        a,b,c,d = (cycle[(i+j)%n] for j in range(-1,3))
        if (set(groups)=={edge(b,c),edge(a,d)}
                and red==far-{edge(a,c),edge(b,d)}):
            return True
    return False


def one_marked_residuals():
    codes = [line.split()[0] for line in CATALOGUE.read_text().splitlines()]
    if len(set(codes))!=365 or len(codes)!=365:
        raise ValueError('the protected-circuit catalogue must have 365 profiles')
    for code in codes:
        n = len(code)-1
        r = tuple(range(n))
        b = tuple(ord(v)-ord('B') for v in code[1:])
        red,blue = path_edges(r),path_edges(b)
        first,second = edge(b[0],b[-1]),edge(r[0],r[-1])
        if first in red and second not in blue:
            yield code,(first,second),red-{first},blue|{first}


def main():
    seen = set()
    smaller = {}
    negative = []
    examples = {}
    for n in range(5,10):
        counts = Counter()
        for cut,cycle,groups,red,blue in small_profiles(n,marked_pairs=1):
            label = f'{n}/{cut}/'+''.join(map(str,cycle))
            if label not in WITNESSES:
                if not is_even_rewired(cycle,groups,red):
                    raise ValueError(f'{label} has no positive witness or analytic obstruction')
                negative.append(label)
                counts['even_rewired'] += 1
                continue
            first,second = WITNESSES[label]
            check_orders(groups,red,blue,first,second)
            seen.add(label)
            if str(n) not in examples:
                examples[str(n)] = literal_layout(groups,red,blue,first,second)
            counts['realizable'] += 1
        smaller[str(n)] = dict(counts)
    residual = Counter()
    for code,groups,red,blue in one_marked_residuals():
        first,second = WITNESSES[code]
        check_orders(groups,red,blue,first,second)
        seen.add(code)
        n = str(len(code)-1)
        if n not in examples:
            examples[n] = literal_layout(groups,red,blue,first,second)
        residual[n] += 1
    if seen != set(WITNESSES):
        raise ValueError('the saved order table must cover exactly the tested cases')
    print(json.dumps({'profiles_through_nine':smaller, 'even_rewired_profiles':negative,
                      'positive_terminal_profiles':dict(residual), 'literal_examples':examples},
                     indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
