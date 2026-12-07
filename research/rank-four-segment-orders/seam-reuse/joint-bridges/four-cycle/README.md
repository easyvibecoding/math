# Four-cycle attachments and upper-sign guards at rank four

English · [繁體中文](README.zh-TW.md) · [Local draft PDF](paper.pdf) · [TeX](paper.tex) · [Previous triangle attachment](../triangle-core/README.md) · [Continuous center motion and disconnected realizations](../center-motion/README.md)

Keep the contacts `PR` and `QS`. Attach `E,G,F,H` to `I,J,K,L` in that cyclic order, with edges `IJ,JK,KL,IL`. Each new support has three designated contacts and each old port has four. Each new support can use any singleton split or remain unsplit. All 256 labelled prescriptions have exact rational witnesses in each of five regimes. The hypergraphs have `76−2k` points and `40−k` segments for `k` unsplit new supports. The replay checks every point against every segment, ranks and degrees included.

| Old layout | Effect in every cycle prescription |
| --- | --- |
| Positive left side and ordered centre | Both right coordinates are negative and `x(PQ) < x(RS) < 0`. The cycle leaves the right-side escape possible. |
| Only the lower mark on `Y` is negative | The same crossing conclusion holds. |
| Only the lower mark on `Z` is negative | The same crossing conclusion holds. |
| `y(QX) < 0` | The old shared marked orders persist, with `y(SW) > 0`. |
| Weaker centre condition with negative `y(RY)` | Both upper marks are positive, with `x(RS) > 0` and `x(RW) > 0`. This refutes combining the two relaxations. |

The [conditional Lean theorem](../JointBridges.lean) shows that both lower signs can be omitted when the two upper marks are positive and the centre contacts stay ordered. The separated blocks fix comparisons between designated contacts. Signs relative to the unmarked intersection require further hypotheses. A [Lean pivot check](FourCycle.lean) and the exact replay show that either proposed fixed-contact rotation can leave a required block. The examples have a nonplanar marked-support minor and lie outside the split-planar class. The [general recognition question](https://arxiv.org/html/2411.13985v4#S7) remains open.

## Replay

From the repository root, with Python 3 and the repository's Lean toolchain available.

```sh
dir=research/rank-four-segment-orders/seam-reuse/joint-bridges/four-cycle
python3 -B "$dir/replay.py" > /tmp/rank-four-cycle-results.json
cmp "$dir/results.json" /tmp/rank-four-cycle-results.json
lake env lean -DwarningAsError=true research/rank-four-segment-orders/seam-reuse/joint-bridges/JointBridges.lean
lake env lean -DwarningAsError=true "$dir/FourCycle.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

The replay uses the [line coefficients](cycle-certificates.json) and the [additional old layout](weak-center-base.json). Its [output](results.json) stores full point-to-segment maps for five fully split instances and one instance with every new support unsplit. All 1,280 cases are regenerated. Lean checks the finite prescription counts, conditional arithmetic and a counterexample to combining the two relaxations. The geometric incidence checks are independent rational computations.
