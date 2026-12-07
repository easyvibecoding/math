"""Optional Z3 generator. The C++ replay checks the emitted witnesses directly."""

from itertools import combinations, pairwise, permutations
from subprocess import check_output
import argparse

from closed_cycle_replay import compare_orders
from six_cycle_replay import pairs, sweep_orders


def orders_for_sweeps(red, blue):
    import z3

    ports=tuple(sorted({red[0],red[-1],blue[0],blue[-1]}))
    edges=dict.fromkeys(pairs(red,False),0)|dict.fromkeys(pairs(blue,False),1)
    literal={(s,a,b):z3.Bool(f"{s}_{a}{b}") for s in range(2) for a,b in combinations(red,2)}
    solver=z3.Solver()

    def before(a,b,which=0):
        return literal[which,a,b] if a<b else z3.Not(literal[which,b,a])

    for (a,b),color in sorted(edges.items()):
        first,second=before(a,b),before(a,b,1)
        solver.add(first==second if color==0 else first!=second)
    for which in range(2):
        for a,b,c in combinations(red,3):
            ab,bc,ac=before(a,b,which),before(b,c,which),before(a,c,which)
            solver.add(z3.Or(z3.Not(ab),z3.Not(bc),ac),z3.Or(ab,bc,z3.Not(ac)))
    pending=sorted({tuple(sorted(sweep)) for start in permutations(ports)
                    for sweep in sweep_orders(start,simultaneous=False)})
    rows={p:z3.And(*(before(a,b) for a,b in pairwise(p))) for p in permutations(ports)}
    witnesses=[]
    while pending:
        trial=pending[0]
        if solver.check(z3.Or(*(rows[v] for v in trial)))!=z3.sat:
            raise ValueError(f"no witnessed projection for {red} {blue} {trial}")
        model=solver.model()

        def order(which):
            return tuple(sorted(red,key=lambda a:sum(z3.is_true(model.eval(before(b,a,which)))
                                                     for b in red if a!=b)))

        alpha,beta=order(0),order(1)
        if not compare_orders(alpha,beta,edges):
            raise ValueError("Z3 returned an invalid pair of orders")
        projection=tuple(v for v in alpha if v in ports)
        if projection not in trial:
            raise ValueError("Z3 missed the requested sweep")
        pending=[sweep for sweep in pending if projection not in sweep]
        witnesses.extend(("".join(alpha),"".join(beta)))
    return witnesses


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("replay",help="compiled port_sweep_frontier replay")
    args=parser.parse_args()
    for size in (11,12,13):
        out=check_output([args.replay,"--list-residuals",str(size)],text=True)
        for blue in out.splitlines():
            if blue.startswith("augmented "):
                continue
            red="".join(chr(65+i) for i in range(1,size))
            print(blue,*orders_for_sweeps(red,blue[1:]))


if __name__=="__main__":
    main()
