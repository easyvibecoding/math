#!/usr/bin/env python3
"""Replay exact-real Tiny BERT logit margins without Torch or a solver."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import struct
from time import perf_counter

import numpy as np

from exact_bounds import BITS, I, S, T, BoundFailure, const, exp, exp_i, gelu, inv, invsqrt, tanh


MODEL = 'Facececersek/bedrock-sentiment-tiny'
REVISION = '16175109a6e476cee0c388d2aac37429ecf964dd'
HASHES = {
    'config.json': 'efe76cdd235b28b436a154dad5581e3568729a67799849da47164a0a6e57d905',
    'model.safetensors': '31ce2b97c97c29e2196e9764e08151268d07e4a5291433985212c279c68a6c98',
    'tokenizer.json': '8406160b692103eb0af606ffd0d7963678491aa8719a131fd165927e64eb5416',
    'tokenizer_config.json': '91edbef9aca430ab79f741eb292d9cb44966c8520e1bed218a2fa918934ca5c8',
}
CONTROLS = {
    'positive': {'label': 1, 'text': 'Excellent movie.', 'input_ids': [101, 6581, 3185, 1012, 102]},
    'negative': {'label': 0, 'text': 'I hated it.', 'input_ids': [101, 1045, 6283, 2009, 1012, 102]},
}
RADII = [Fraction(0), *(Fraction(1, 1 << k) for k in (34, 31, 28, 24, 20, 19))]
METHODS = ('box', 'vertex', 'taylor')
WIDTH, HEADS, INNER, LAYERS = 128, 2, 512, 2
SCHEMA = 'bedrock-shared-embedding-v1'


def checkpoint(directory):
    blobs = {name: (directory/name).read_bytes() for name in HASHES}
    for name, fingerprint in HASHES.items():
        if sha256(blobs[name]).hexdigest() != fingerprint:
            raise ValueError('checkpoint hash mismatch: '+name)
    cfg = json.loads(blobs['config.json'])
    expected = {'architectures': ['BertForSequenceClassification'], 'model_type': 'bert',
                'hidden_size': WIDTH, 'num_hidden_layers': LAYERS, 'num_attention_heads': HEADS,
                'intermediate_size': INNER, 'layer_norm_eps': 1e-12, 'hidden_act': 'gelu',
                'is_decoder': False, 'add_cross_attention': False,
                'id2label': {'0':'NEGATIVE', '1':'POSITIVE'}}
    if any(cfg.get(k) != v for k,v in expected.items()):
        raise ValueError('incompatible checkpoint architecture')
    data = blobs['model.safetensors']
    end = struct.unpack_from('<Q', data)[0] + 8
    header = json.loads(data[8:end])
    weights = {}
    for name, row in header.items():
        if name == '__metadata__':
            continue
        if row['dtype'] != 'F32':
            raise ValueError('unexpected checkpoint tensor precision')
        start, stop = row['data_offsets']
        weights[name] = np.frombuffer(memoryview(data)[end+start:end+stop], dtype='<f4').reshape(row['shape'])
    return weights


def initial(weights, ids):
    n = len(ids)
    def load(key, indices):
        return I.binary32(weights['bert.embeddings.'+key+'.weight'][indices])
    return (load('word_embeddings', ids) + load('position_embeddings', slice(n)) +
            load('token_type_embeddings', 0))


def embedding_box(base, radius, profile, method, offset):
    direction = np.zeros(base.lo.shape, dtype=np.int64)
    direction[1, :2] = [1,-1]
    direction[2, :2] = [-1,1]
    if profile == 'shifted':
        direction[1] += 8
        direction[2] -= 8
    direction_grid = I.constant(S * direction)
    slope = I.rational(radius.numerator, radius.denominator) * direction_grid
    if offset:
        base = base + I.rational(offset.numerator, offset.denominator) * direction_grid
    x = T(base, slope, np.zeros_like(base.lo))
    return x if method == 'taylor' else T.const(x.hull)


def vertex_attention(scores, values):
    """A per-output optimal weighted-average box bound before grid rounding."""
    ws = exp_i(scores)
    n = scores.lo.shape[-1]
    shape = values.lo.shape
    lo = np.empty(shape, dtype=np.int64)
    hi = np.empty(shape, dtype=np.int64)
    for h,i,c in np.ndindex(shape):
        a = [int(x) for x in ws.lo[h,i]]
        b = [int(x) for x in ws.hi[h,i]]
        if sum(a) <= 0:
            raise BoundFailure('vertex denominator includes zero')
        for objective, result, want_min in ((values.lo, lo, True),(values.hi, hi, False)):
            y = [int(x) for x in objective[h,:,c]]
            total = sum(a)
            num = sum(w * x for w,x in zip(a,y,strict=True))
            best = num // total if want_min else -((-num)//total)
            for k in sorted(range(n), key=y.__getitem__, reverse=not want_min):
                delta = b[k] - a[k]
                num += delta*y[k]
                total += delta
                candidate = num // total if want_min else -((-num)//total)
                best = min(best, candidate) if want_min else max(best, candidate)
            result[h,i,c] = best
    return T.const(I(lo,hi))


class Model:
    def __init__(self, weights):
        self.weights = weights
        self.parameters = {}

    def p(self, name):
        if name not in self.parameters:
            key = 'bert.'+name if not name.startswith('classifier.') else name
            self.parameters[name] = T.const(I.binary32(self.weights[key]))
        return self.parameters[name]

    def linear(self, x, name):
        return x @ self.p(name+'.weight').transpose(1,0) + self.p(name+'.bias')

    def ln(self, x, name):
        centered = x - x.sum(-1, True).divide_int(WIDTH)
        var = centered.square().sum(-1, True).divide_int(WIDTH) + const(1, 10**12)
        return centered * invsqrt(var) * self.p(name+'.gamma') + self.p(name+'.beta')

    def evaluate(self, control, radius, profile, method, offset=Fraction(0)):
        n = len(control['input_ids'])
        x = embedding_box(initial(self.weights, control['input_ids']), radius, profile, method, offset)
        x = self.ln(x, 'embeddings.LayerNorm')
        for layer in range(LAYERS):
            pre = f'encoder.layer.{layer}.'
            q,k,v = (self.linear(x, pre+'attention.self.'+role).reshape(n,HEADS,WIDTH//HEADS)
                    .transpose(1,0,2) for role in ('query','key','value'))
            scores = (q @ k.transpose(0,2,1)).divide_int(8)
            shift = scores.c.mid.max(axis=-1, keepdims=True)
            scores = scores - T.const(I.constant(shift))
            if method == 'vertex':
                context = vertex_attention(scores.hull, v.hull)
            else:
                ex = exp(scores)
                mass = ex.sum(-1, True)
                # Choose an exact dyadic pivot, then take one quotient per output.
                pivot = T.const(I.constant(((ex.c @ v.c) * mass.c.reciprocal()).mid))
                deviations = v[:,None,:,:] - pivot[:,:,None,:]
                context = pivot + (ex[:,:,:,None]*deviations).sum(-2) * inv(mass)
            b = context.transpose(1,0,2).reshape(n,WIDTH)
            x = self.ln(x + self.linear(b, pre+'attention.output.dense'), pre+'attention.output.LayerNorm')
            h = gelu(self.linear(x, pre+'intermediate.dense'))
            x = self.ln(x + self.linear(h, pre+'output.dense'), pre+'output.LayerNorm')
        p = tanh(self.linear(x[:1], 'pooler.dense'))
        weight = self.p('classifier.weight')
        bias = self.p('classifier.bias')
        k = control['label']
        margin = p @ (weight[k]-weight[1-k]).reshape(WIDTH,1) + bias[k]-bias[1-k]
        logits = self.linear(p, 'classifier')
        return margin.hull, logits.hull


def enclosing_record(model, case, radius, profile, method):
    info = {'case': case, 'radius': str(radius), 'profile': profile, 'method': method}
    try:
        margin, logits = model.evaluate(CONTROLS[case], radius, profile, method)
    except BoundFailure as err:
        return {**info, 'result': 'unknown', 'reason': str(err)}
    low, high = int(margin.lo.item()), int(margin.hi.item())
    return {**info, 'result': 'positive' if low > 0 else 'unknown', 'margin': [low, high],
            'logits': [list(map(int, logits.lo[0])), list(map(int, logits.hi[0]))]}


def certificate(model, cases, profiles, radii, report=None, methods=METHODS):
    rows = []
    for case in cases:
        for profile in profiles:
            for radius in radii:
                for method in methods:
                    t0 = perf_counter()
                    row = enclosing_record(model, case, radius, profile, method)
                    if report:
                        report(row, perf_counter()-t0)
                    rows.append(row)
    return {'schema':SCHEMA, 'model':MODEL, 'revision':REVISION, 'grid_bits':BITS,
            'hashes':HASHES, 'controls':CONTROLS, 'rows':rows}


def verify(model, claimed):
    if set(claimed) != {'schema','model','revision','grid_bits','hashes','controls','rows'}:
        raise ValueError('unexpected certificate fields')
    base = certificate(model, [], [], [])
    if any(claimed[k] != v for k,v in base.items() if k != 'rows'):
        raise ValueError('model or input contract mismatch')
    actual = []
    seen = set()
    for row in claimed['rows']:
        case, profile, method = row['case'], row['profile'], row['method']
        radius = Fraction(row['radius'])
        key = (case, profile, method, radius)
        if (case not in CONTROLS or profile not in ('centered','shifted') or method not in METHODS or
            not 0 <= radius <= 1 or key in seen):
            raise ValueError('unsupported or duplicate parameter claim')
        seen.add(key)
        got = enclosing_record(model, case, radius, profile, method)
        if got != row:
            raise ValueError(f'unsound or mismatched certificate at {key}: computed {got}')
        actual.append(got)
    if not any(row['result']=='positive' for row in actual):
        raise ValueError('certificate has no strict positive result')
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint', type=Path)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--generate', type=Path)
    group.add_argument('--verify', type=Path)
    parser.add_argument('--case', choices=sorted(CONTROLS), action='append')
    parser.add_argument('--profile', choices=('centered','shifted'), action='append')
    parser.add_argument('--radius', type=Fraction, action='append')
    parser.add_argument('--method', choices=METHODS, action='append')
    args = parser.parse_args()
    if args.radius and any(not 0 <= r <= 1 for r in args.radius):
        parser.error('radius must lie in [0,1]')
    model = Model(checkpoint(args.checkpoint))
    if args.verify:
        rows = verify(model, json.loads(args.verify.read_text()))
        print(json.dumps({'verified':len(rows), 'strict_positive':sum(r['result']=='positive' for r in rows)}))
    else:
        cert = certificate(model, args.case or list(CONTROLS), args.profile or ['centered','shifted'],
                           args.radius or RADII, lambda r,t: print(json.dumps({'case_seconds':t, **r}),flush=True),
                           args.method or METHODS)
        args.generate.write_text(json.dumps(cert, indent=2)+'\n')


if __name__ == '__main__':
    main()
