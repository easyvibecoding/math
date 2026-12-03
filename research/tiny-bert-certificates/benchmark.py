#!/usr/bin/env python3
"""Three rotated, fresh-process replays of the same one-cell comparison."""
import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import platform
import resource
from statistics import median
import subprocess
import sys
from time import perf_counter

import numpy as np

from check import METHODS, Model, checkpoint, enclosing_record


RADIUS = Fraction(1, 1 << 28)


def worker(directory, method):
    t0 = perf_counter()
    model = Model(checkpoint(directory))
    load = perf_counter()-t0
    t0 = perf_counter()
    row = enclosing_record(model, 'positive', RADIUS, 'centered', method)
    seconds = perf_counter()-t0
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return {'seconds':seconds, 'checkpoint_seconds':load, 'row':row,
            'peak_process_rss_bytes':rss if sys.platform=='darwin' else rss*1024}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint_dir', type=Path)
    parser.add_argument('--worker', choices=METHODS)
    args = parser.parse_args()
    if args.worker:
        print(json.dumps(worker(args.checkpoint_dir, args.worker)))
        return
    before = os.getloadavg()
    env = dict(os.environ, OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', OMP_NUM_THREADS='1')
    trials = {m:[] for m in METHODS}
    order = []
    for i in range(len(METHODS)):
        seq = METHODS[i:] + METHODS[:i]
        order.append(seq)
        for method in seq:
            data = subprocess.check_output([sys.executable,'-B',str(Path(__file__).resolve()),
                                            str(args.checkpoint_dir),'--worker',method],env=env,
                                           text=True, timeout=60)
            trials[method].append(json.loads(data))
    medians = {m: median([row['seconds'] for row in records]) for m,records in trials.items()}
    mad = {m: median([abs(row['seconds']-medians[m]) for row in records]) for m,records in trials.items()}
    print(json.dumps({'platform': platform.platform(), 'python':platform.python_version(), 'numpy':np.__version__,
                      'cpus':os.cpu_count(), 'load_before':before, 'load_after':os.getloadavg(), 'order':order,
                      'trials':trials, 'median_seconds':medians, 'median_abs_deviation_seconds':mad}, indent=2))


if __name__ == '__main__':
    main()
