"""Verify the nine-line placements and their literal segment incidences."""

import argparse
import json
from hashlib import sha256
from itertools import product

from nine_carrier import ADJACENCY, EDGES, FRAME, HERE, LABELS, LEFT, RIGHT, check_connectivity
from carriers import apply_action, orbit_actions
from verify import literal_hypergraph, require, split_options, verify_intersections


def check(raw, witness):
    record = json.loads(raw)
    actions = orbit_actions(EDGES, LABELS)
    require(len(actions) == 2, "unexpected symmetry")
    codes = set(product(range(3), repeat=len(LABELS)))
    orbits = {min(apply_action(code, action) for _, action in actions) for code in codes}
    proofs = {}
    for payload in record["layouts"]:
        require(len(payload) == len(LEFT + RIGHT), "certificate needs six private lines")
        require(all(len(row) == 3 and all(type(v) is int for v in row) and any(row[:2])
                    for row in payload), "invalid integer line")
        lines = {**FRAME, **dict(zip(LEFT + RIGHT, map(tuple, payload)))}
        crossings = verify_intersections(lines)
        choices = split_options(lines, crossings, ADJACENCY, LABELS)
        for code in product(*choices):
            for rename, action in actions:
                image = apply_action(code, action)
                proofs.setdefault(image, (lines, rename))
    require(codes == proofs.keys(), f"missing {len(codes - proofs.keys())} labelled prescriptions")

    def literal(code):
        layout, rename = proofs[code]
        lines = {v: layout[u] for u, v in rename.items()}
        points, segments = literal_hypergraph(lines, EDGES, code, LABELS)
        require((len(points), len(segments)) == (34, 18), "incorrect literal lift size")
        return {"prescription": "".join(map(str, code)), "lines": lines,
                "points": {p: list(map(str, points[p])) for p in sorted(points)},
                "segments": {e: [list(map(str, a)), list(map(str, b))]
                             for e, (a, b) in segments.items()}}

    if witness is not None:
        require(len(witness) == len(LABELS) and all(i in "012" for i in witness),
                "invalid prescription")
        return literal(tuple(map(int, witness)))
    for code in sorted(orbits):
        literal(code)
    return {"certificate_sha256": sha256(raw).hexdigest(),
            "supports": len(LABELS), "marked_intersections": len(EDGES),
            "connectivity_deletions_checked": check_connectivity(),
            "automorphisms": len(actions), "labelled_prescriptions": len(codes),
            "orbits": len(orbits), "exact_geometry_certificates": len(record["layouts"]),
            "literal_hypergraph_checks": len(orbits), "points_per_literal_hypergraph": 34,
            "segments_per_literal_hypergraph": 18}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", help="nine digits in XYZPQVRSU order")
    args = parser.parse_args()
    print(json.dumps(check((HERE / "certificates.json").read_bytes(), args.witness), indent=2))
