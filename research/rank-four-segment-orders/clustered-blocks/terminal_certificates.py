#!/usr/bin/env python3
"""Integer CNF for terminal protected pairs with a fixed red cycle."""

from itertools import combinations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import argparse


class CNF:
    def __init__(self):
        self.maximum = 1
        self.clauses = [(-1,)]  # Literal 1 is false.
        self.conjunctions = {}

    def variable(self):
        self.maximum += 1
        return self.maximum

    def clause(self, *literals):
        literals = tuple(dict.fromkeys(a for a in literals if a != 1))
        if -1 in literals or any(-value in literals for value in literals):
            return
        self.clauses.append(literals)

    def conjunction(self, a, b):
        if 1 in (a, b) or a == -b:
            return 1
        if a == -1 or a == b:
            return b
        if b == -1:
            return a
        key = tuple(sorted((a, b)))
        if key not in self.conjunctions:
            term = self.variable()
            self.clause(-term, a)
            self.clause(-term, b)
            self.clause(term, -a, -b)
            self.conjunctions[key] = term
        return self.conjunctions[key]

    def exactly_two(self, literals):
        # State bits indicate at least one and at least two selected edges.
        one = two = 1
        for x in literals:
            self.clause(-x, -two)
            new_one = self.variable()
            self.clause(-one, new_one)
            self.clause(-x, new_one)
            self.clause(one, x, -new_one)
            pair = self.conjunction(one, x)
            new_two = self.variable()
            self.clause(-two, new_two)
            self.clause(-pair, new_two)
            self.clause(two, pair, -new_two)
            one, two = new_one, new_two
        self.clause(two)

    def write(self, path):
        with path.open('w') as output:
            output.write(f'p cnf {self.maximum} {len(self.clauses)}\n')
            for clause in self.clauses:
                output.write(' '.join(map(str, (*clause, 0)))+'\n')


def make_formula(n):
    if n < 11:
        raise ValueError('the encoding is for augmented sizes at least eleven')
    cnf = CNF()
    nodes = range(n)
    red = [((i-1) % n, (i+1) % n) for i in nodes]

    def consecutive(a, b):
        return b in red[a]

    blue = {(a,b): cnf.variable() for a,b in combinations(nodes, 2) if not consecutive(a,b)}

    def B(a,b):
        return blue.get(tuple(sorted((a,b))), 1)

    def P(a):
        return -1 if a in (0,1,n-1) else B(0,a)

    for v in nodes:
        cnf.exactly_two([B(v,w) for w in nodes if B(v,w) != 1])
        flags = [cnf.conjunction(B(v,u), B(v,(u+1)%n)) for u in nodes]
        cnf.clause(P(v), B(*red[v]), *flags)

    for i in nodes:
        p,u,a,b,j,q = ((i+t)%n for t in range(6))
        # Red two-vertex change on u,a,b,j. Its alternate blue exits
        # can collide with a retained red edge only at q or p.
        cnf.clause(P(a),P(b),-B(a,j),-B(b,u),B(u,j),B(a,q),B(b,p))
        blocked = [cnf.conjunction(B(b,r),B(a,s)) for r in nodes for s in red[r]
                   if r not in (u,a,b,j) and s not in (u,a,b,j)]
        blocked += [cnf.conjunction(B(b,p),B(a,q)),cnf.conjunction(B(b,q),B(a,p))]
        cnf.clause(P(u),P(a),P(b),P(j),-B(b,u),-B(u,j),-B(j,a),B(p,q),*blocked)

    for c,d in blue:
        for b in red[d]:
            for e in red[c]:
                if len({b,c,d,e})!=4 or consecutive(b,e):
                    continue
                a = next(v for v in red[c] if v!=e)
                f = next(v for v in red[d] if v!=b)
                cnf.clause(P(c),P(d),-B(b,c),-B(c,d),-B(d,e),B(a,e),B(b,f))

    for i in nodes:
        for step in (1,-1):
            a,x,b,y,z,c = ((i+t*step)%n for t in range(6))
            cnf.clause(P(x),P(y),P(z),-B(b,z),-B(z,x),-B(x,y),B(a,b),B(b,c),B(y,a),B(y,c))
            left,b,z,x,y,d = ((i+t*step)%n for t in range(6))
            cnf.clause(P(x),P(y),P(z),-B(x,b),-B(b,y),-B(y,z),B(b,d),B(x,d),B(z,d),B(x,left),B(z,left))
        r,b,u,j,a,s = ((i+t)%n for t in range(6))
        blocked = [cnf.conjunction(B(p,u),B(j,q)) for p in nodes for q in red[p]
                   if p not in (u,a,b,j) and q not in (u,a,b,j)]
        blocked += [cnf.conjunction(B(r,u),B(j,s)),cnf.conjunction(B(s,u),B(j,r))]
        cnf.clause(P(u),P(a),P(b),P(j),-B(u,a),-B(a,b),-B(b,j),B(r,s),*blocked)
    return cnf, blue



SIZES = range(14, 46)
HERE = Path(__file__).resolve().parent
CHECKER = HERE.parents[1]/'real-ks-ten-bases'/'evidence'/'CheckLRAT.lean'


def verify(lean, sizes):
    with TemporaryDirectory(prefix='rank-four-lrat.') as temporary:
        cnf_path = Path(temporary)/'terminal.cnf'
        proof_path = Path(temporary)/'terminal.lrat'
        for n in sizes:
            packed = HERE/'terminal-proofs'/f'{n}.lrat.zst'
            cnf, _ = make_formula(n)
            cnf.write(cnf_path)
            run(['zstd','-q','-d','-f',str(packed),'-o',str(proof_path)],check=True)
            report = run([lean,'-j','1','--run',str(CHECKER),str(cnf_path),str(proof_path)],
                         check=True,capture_output=True,text=True)
            print(f'{n}: {report.stdout.strip()}',flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subcommands = parser.add_subparsers(dest='command',required=True)
    check = subcommands.add_parser('verify',help='rebuild CNFs and replay the archived Lean LRAT proofs')
    check.add_argument('--lean',default='lean')
    check.add_argument('sizes',type=int,nargs='*')
    write = subcommands.add_parser('write',help='write a standalone DIMACS formula')
    write.add_argument('size',type=int)
    write.add_argument('destination',type=Path)
    args = parser.parse_args()
    if args.command == 'write':
        formula, _ = make_formula(args.size)
        formula.write(args.destination)
    else:
        if any(n not in SIZES for n in args.sizes):
            parser.error('replay sizes must be between 14 and 45')
        verify(args.lean,args.sizes or SIZES)


if __name__ == '__main__':
    main()
