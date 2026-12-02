# Wall-clock benchmark replay

English · [繁體中文](README.zh-TW.md) · [CPU load and compilation](load.json) · [Comparison summary](summary.json)

The December 2, 2026 replay ran one experiment at a time on the same Apple M2 Mac. Workload seeds, datasets, solver settings, and model revision stayed fixed. Native compilation, model startup, and preprocessing have their own measurements. OpenBLAS, OpenMP and Accelerate were limited to one thread for the numerical runs.

Two consecutive one-second samples with at least 85% system-wide CPU idle time were required before each run. The two post-run samples are also recorded. Sustained post-run idle below 80% triggers a repeat of the entire benchmark, with both attempts retained in the load log. Timing medians use all recorded samples of the accepted run. MAD is the median absolute deviation from the median. Repeats use untimed warmups and rotate or alternate the comparison order. These controls measure quiet-host wall-clock performance on the recorded machine.

| Benchmark | Timed methods and raw samples |
|---|---|
| Neural activation thresholds | Expansion, interval propagation, and partition certificates. [Timing data](../verification-representations/neural/results.json) |
| Coupled attention | Graph construction and checking, and the seeded QK search. [Timing data](../verification-representations/neural/coupled-attention/results.json) |
| Quadratic minimum | Adaptive subdivision and uniform-grid checks, including capped probes. [Timing data](../verification-representations/neural/coupled-attention/minimum/results.json) |
| Periodic circuits | Selected and full-field FFT against fresh SuperLU. Exact residual checking is separate. [Timing data](../verification-representations/fourier/benchmark-results.json) |
| Craig free symbol | Directed interval and midpoint corner sweeps, with setup listed separately. [Timing data](../verification-representations/craig/timing-replay.json) |
| Text classification | Fixed-slot and packed exhaustive scans against conditional case grouping. [Timing data](../verification-representations/neural/sentiment-stability/results.json) |
| Revision edit distance | Four reference settings and certified splits on pinned histories. [CPython](../certified-edit-distance/cpython-results.json) · [SQLite](../certified-edit-distance/sqlite-results.json) |
| Dependency cycles | Three SCC or return-path baselines and the optional-edge index. [Timing data](../dependency-cycles/results.json) |
| Range spanning forests | Three reused-baseline settings and full interval classification. [Timing data](../range-spanning-forest/results.json) |

The prior figures are preserved in the commit immediately before the replay, with the same result paths. The new proof, verdict, and workload checks use the same fixtures. [Earlier measurements](https://github.com/easyvibecoding/math/tree/0d09c26a98c2d3d6aebe3422797b1fab7cfb0178)

The activation and Craig results use the historical Python 3.15.2 runtime. Two preliminary Python 3.12.8 runs are kept as version probes and excluded from comparisons. [Version probes](version-probes.json)

With 256 changed bonds on the \(48\times48\) grid, selected FFT moved ahead of full-field FFT in the medians. Their new medians differ by 49 microseconds, within either method's MAD. Sparse direct remains slower than both in that case. The certified edit method also crossed parity in two batches without candidate cuts, with one crossing in each direction. All six full-file edit batches still favor certification. [Fourier samples](../verification-representations/fourier/benchmark-results.json) · [Edit-distance samples](../certified-edit-distance/cpython-results.json)

To apply the same wait and recording rule, prepend the following command to a topic's reproduction command.

~~~bash
python3.12 -B scripts/measure-benchmark.py --label experiment --receipt /tmp/cpu-load.json -- command arguments
~~~
