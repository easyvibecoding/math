#!/usr/bin/env python3
"""Uniform subdivision with exact rational coverage of one shared line."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
from time import perf_counter

from check import CONTROLS, HASHES, MODEL, REVISION, BITS, Model, BoundFailure, checkpoint


def split_certificate(model, case, radius, depth):
    if not 0 < radius <= 1 or depth not in range(7):
        raise ValueError('unsupported split domain')
    cells = 1 << depth
    half_width = radius / cells
    rows = []
    for i in range(cells):
        left = -radius + 2*i*half_width
        right = left + 2*half_width
        center = left + half_width
        row = {'endpoints': [str(left), str(right)]}
        try:
            margin, _ = model.evaluate(CONTROLS[case], half_width, 'centered', 'taylor', offset=center)
            low, high = int(margin.lo.item()), int(margin.hi.item())
            row.update({'result': 'positive' if low > 0 else 'unknown', 'margin': [low, high]})
        except BoundFailure as err:
            row.update({'result': 'unknown', 'reason': str(err)})
        rows.append(row)
    return {'schema': 'bedrock-shared-embedding-split-v1', 'model': MODEL, 'revision': REVISION,
            'hashes': HASHES, 'grid_bits': BITS, 'case': case, 'control': CONTROLS[case],
            'radius': str(radius), 'depth': depth, 'rows': rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint_dir', type=Path)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--generate', type=Path)
    group.add_argument('--verify', type=Path)
    parser.add_argument('--case', choices=CONTROLS, default='positive')
    parser.add_argument('--radius', type=Fraction, default=Fraction(1,1<<17))
    parser.add_argument('--depth', type=int, default=3)
    args = parser.parse_args()
    model = Model(checkpoint(args.checkpoint_dir))
    t0 = perf_counter()
    if args.verify:
        claimed = json.loads(args.verify.read_text())
        depth = claimed['depth']
        if type(depth) is not int or depth not in range(7) or len(claimed['rows']) != 1 << depth:
            raise ValueError('subdivision cell count mismatch')
        actual = split_certificate(model, claimed['case'], Fraction(claimed['radius']), depth)
        if actual != claimed:
            raise ValueError('subdivision mismatch')
    else:
        actual = split_certificate(model, args.case, args.radius, args.depth)
        args.generate.write_text(json.dumps(actual, indent=2)+'\n')
    passed = [r['margin'][0] for r in actual['rows'] if r['result']=='positive']
    strict = len(passed) == len(actual['rows'])
    print(json.dumps({'radius':actual['radius'], 'cell_count':len(actual['rows']),
                      'verified_cells':len(passed), 'strict_positive':strict,
                      'margin_lower':min(passed) if strict else None, 'grid_bits':BITS,
                      'replay_seconds':perf_counter()-t0}))


if __name__ == '__main__':
    main()
