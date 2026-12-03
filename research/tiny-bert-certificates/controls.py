#!/usr/bin/env python3
"""Independent small controls for interval primitives and checkpoint replay."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
import argparse
import json
from pathlib import Path
import sys

import numpy as np

from check import CONTROLS, Model, checkpoint, verify, vertex_attention
from exact_bounds import I, T, S, cdf_point, exp_i, exp_point, tanh_point


def includes(i, target):
    return Fraction(int(i.lo.item()), S) <= target <= Fraction(int(i.hi.item()), S)


def controls(model, certificate):
    # Exercise widening from machine integers to Python arbitrary integers.
    x = I.rational(600, 7)
    y = I.rational(-1033, 7)
    assert includes(x * y, Fraction(-619800, 49))
    assert includes(I.rational(3, 8).reciprocal(), Fraction(8,3))
    assert includes(I.rational(4, 81).sqrt(), Fraction(2,9))
    assert exp_point(0)[0] <= S <= exp_point(0)[1]
    assert cdf_point(0) == (S // 2,S // 2)
    for endpoint in (1, S//16, 5*S, 9*S, 10*S, 31*S):
        lo,hi = cdf_point(endpoint)
        assert cdf_point(-endpoint) == (S-hi, S-lo)
        tlo,thi = tanh_point(endpoint)
        assert tanh_point(-endpoint) == (-thi, -tlo)

    trial = T(I.rational(3,2), I.rational(1,4), np.array(S//8))
    other = T(I.rational(-1,8), I.rational(-5,4), np.array(S//16))
    enclosure = trial * other
    for t,e,f in product([Fraction(-1),Fraction(-1,2),Fraction(0),Fraction(7,8),Fraction(1)], repeat=3):
        v = (Fraction(3,2) + t/4 + e/8) * (-Fraction(1,8) - 5*t/4 + f/16)
        low = Fraction(int(enclosure.c.lo.item()),S) + t*Fraction(int(enclosure.a.lo.item()),S)
        high = Fraction(int(enclosure.c.hi.item()),S) + t*Fraction(int(enclosure.a.hi.item()),S)
        if t < 0:
            low,high = high,low
        error = Fraction(int(enclosure.r.item()), S)
        assert low-error <= v <= high+error

    # Exhaust all 2^4 score-weight corner choices, against sorted thresholds.
    sl = np.broadcast_to(np.array([-2*S, -S, -S//2, -4*S]), (1,4,4)).copy()
    sh = sl + S//2
    values = I(np.array([[[-S, S//2], [S,2*S], [2*S,-S], [S, -2*S]]]),
               np.array([[[-S, S//2], [S,2*S], [2*S,-S], [S, -2*S]]]) + S//4)
    scores = I(sl,sh)
    weights = exp_i(scores)
    actual = vertex_attention(scores, values).hull
    for row,k in np.ndindex((4,2)):
        corners = list(product(*zip(map(int,weights.lo[0,row]), map(int,weights.hi[0,row]), strict=True)))
        def objs(v):
            return [Fraction(sum(int(a)*w for a,w in zip(v,ws,strict=True)), sum(ws)) for ws in corners]
        lower = min(objs(values.lo[0,:,k]))
        upper = max(objs(values.hi[0,:,k]))
        assert actual.lo[0,row,k] == lower.numerator // lower.denominator
        assert actual.hi[0,row,k] == -((-upper.numerator) // upper.denominator)

    # A forged strict lower endpoint must be rejected on replay.
    target = next(row for row in certificate['rows'] if row['case']=='positive' and
                  row['profile']=='centered' and row['method']=='taylor' and row['radius']=='1/1048576')
    assert target['result']=='positive'
    valid = dict(certificate, rows=[target])
    verify(model, valid)
    forged = deepcopy(valid)
    forged['rows'][0]['margin'][0] += 1
    try:
        verify(model, forged)
    except ValueError as err:
        if 'mismatched certificate' not in str(err):
            raise
    else:
        raise AssertionError('forgery accepted')

    # The two transfer profiles differ by row-constant shifts; verify that the
    # shared-parameter evaluator computed identical final intervals for both.
    taylor = {(r['case'], r['radius'], r['profile']): {k:v for k,v in r.items() if k != 'profile'}
              for r in certificate['rows'] if r['method']=='taylor'}
    for case,radius,profile in taylor:
        if profile=='centered':
            assert taylor[case,radius,profile] == taylor[case,radius,'shifted']
    return {'interval_controls':'passed','affine_product_controls':125,'vertex_corner_checks':8,
            'tampered_endpoint':'rejected','shift_invariance_pairs':len(taylor)//2}


def float_controls(repo, directory, certificate):
    sys.path.insert(0, str(repo/'research/verification-representations/neural/sentiment-stability'))
    from runtime import BertRuntime

    runtime = BertRuntime(directory)
    torch = runtime.torch
    results = {}
    for name, case in CONTROLS.items():
        ids = runtime.encode([case['text']])[0]
        assert ids == case['input_ids']
        row = next(r for r in certificate['rows'] if r['case']==name and r['radius']=='0'
                   and r['profile']=='centered' and r['method']=='vertex')
        incoming = torch.tensor([ids])
        with torch.inference_mode():
            base = runtime.model(input_ids=incoming, attention_mask=torch.ones_like(incoming),
                                 token_type_ids=torch.zeros_like(incoming)).logits.tolist()[0]
        maxdiff = 0.0
        if 'logits' in row:
            for j in range(2):
                assert row['logits'][0][j]/S <= base[j] <= row['logits'][1][j]/S
        for d in [0, 12, 16, 19, 20]:
            radius = 2.0**(-d) if d else 0.0
            for profile in ('centered','shifted'):
                for parameter in (-radius, radius):
                    with torch.inference_mode():
                        e = runtime.model.bert.embeddings.word_embeddings(incoming).clone()
                        e[0,1,0] += parameter
                        e[0,1,1] -= parameter
                        e[0,2,0] -= parameter
                        e[0,2,1] += parameter
                        if profile=='shifted':
                            e[0,1,:] += 8*parameter
                            e[0,2,:] -= 8*parameter
                        out = runtime.model(inputs_embeds=e, attention_mask=torch.ones_like(incoming),
                                            token_type_ids=torch.zeros_like(incoming)).logits.tolist()[0]
                    maxdiff = max(maxdiff, max(abs(a-b) for a,b in zip(base,out,strict=True)))
        results[name] = {'input_ids':ids, 'base_float32_logits':base, 'max_probe_logit_difference':maxdiff}
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint_dir', type=Path)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--repo-for-float-control', type=Path)
    args = parser.parse_args()
    cert = json.loads(args.certificate.read_text())
    result = controls(Model(checkpoint(args.checkpoint_dir)), cert)
    if args.repo_for_float_control:
        result['exploratory_float32_probes'] = float_controls(args.repo_for_float_control, args.checkpoint_dir, cert)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
