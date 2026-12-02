"""Convert a TNTP network's free-flow link times to integer DIMACS costs."""

from argparse import ArgumentParser
from decimal import Decimal, ROUND_HALF_UP
from pathlib import Path


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    vertices = None
    arcs = []
    for raw in args.input.read_text(encoding="utf-8-sig").splitlines():
        line = raw.strip()
        if not line or line.startswith("~"):
            continue
        if line.startswith("<NUMBER OF NODES>"):
            vertices = int(line.partition(">")[2])
        if line.startswith("<"):
            continue
        u, v, _, _, cost, *_ = line.rstrip(";").split()
        ticks = (Decimal(cost) * 1000).to_integral_value(rounding=ROUND_HALF_UP)
        if not 0 <= ticks < 2**31 - 1:
            raise ValueError("free-flow time is out of range")
        arcs.append((int(u), int(v), int(ticks)))
    if vertices is None or not arcs:
        raise ValueError("missing network metadata or links")
    with args.output.open("w") as out:
        print(f"p sp {vertices} {len(arcs)}", file=out)
        for u, v, cost in arcs:
            print(f"a {u} {v} {cost}", file=out)


if __name__ == "__main__":
    main()
