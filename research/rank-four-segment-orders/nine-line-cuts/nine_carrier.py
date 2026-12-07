"""The two-triangle carrier, with shared marked path XY,YZ."""

import sys
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "eight-line-cuts"))

from carriers import BOUNDARY, FRAME, neighbors

LEFT, RIGHT = "PQV", "RSU"
LABELS = BOUNDARY + LEFT + RIGHT
EDGES = frozenset(tuple(sorted(e)) for e in (
    "XY", "YZ", "PQ", "PV", "QV", "XP", "YQ", "XV", "ZV",
    "RS", "RU", "SU", "YR", "ZS", "XU", "ZU",
))
ADJACENCY = neighbors(EDGES, LABELS)


def check_connectivity():
    """Check every deletion of zero, one or two carrier vertices."""
    checked = 0
    for n in range(3):
        for removed in combinations(LABELS, n):
            remaining = set(LABELS) - set(removed)
            visit = [min(remaining)]
            seen = set(visit)
            while visit:
                for neighbor in ADJACENCY[visit.pop()]:
                    if neighbor in remaining and neighbor not in seen:
                        seen.add(neighbor)
                        visit.append(neighbor)
            if seen != remaining:
                raise ValueError(f"carrier disconnects after deleting {removed}")
            checked += 1
    return checked
