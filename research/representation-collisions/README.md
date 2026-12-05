# When an Input Domain Exposes a Representation Collision

English · [繁體中文](README.zh-TW.md) · [Zenodo v2](https://doi.org/10.5281/zenodo.24854129)

Two inputs that produce one hidden state must receive one prediction. If their true values differ by \(d\), at least one absolute error is \(d/2\) or larger. For bounded real labels and unrestricted readouts, the exact best worst-case error is half the supremum of the label diameters of the hidden-state fibers.

The model takes \(x=(u,b)\), with true label \(b\in\{-1,1\}\), retains \(h=(\operatorname{ReLU}(u+3),0)\), and predicts \(f=h_1-3\). For \(0\le r\le3/2\), the lawful input domain restricts each label to \(u\in[b-r,b+r]\). The weights and truth function stay fixed when \(r\) changes. Absolute error **at least** one counts as failure, and a zero sign score predicts \(+1\). The population experiment gives the labels equal prior mass and samples uniformly within each label interval. [Working note and proofs](note.pdf)

| \(r\) | Worst absolute error of \(f\) | Best worst absolute error from \(h\) | Population probability of loss \(\ge1\) | Population classification error |
|:--|--:|--:|--:|--:|
| \(99/100\) | \(99/100\) | \(0\) | \(0\) | \(0\) |
| \(1\) | \(1\) | \(1\) | \(0\) | \(0\) |
| \(101/100\) | \(101/100\) | \(1\) | \(1/101\) | \(1/202\) |
| \(3/2\) | \(3/2\) | \(1\) | \(1/3\) | \(1/6\) |

At \(r=1\), \((0,-1)\) and \((0,1)\) first produce the same hidden state \((3,0)\). The common score has zero probability in the continuous evaluation. The increase in the fixed model's worst error follows directly from enlarging its input set. The shared hidden state gives the separate, readout-independent obstruction.

## Controls

- **Reweighting.** With \(D_{3/2}\) unchanged, raising each class's mass on the shared interval from \(1/100\) to \(1/2\) raises classification error from \(1/200\) to \(1/4\). The fixed worst loss stays at \(3/2\).
- **Matching both marginals and correlation.** On four equally likely score values, two laws have identical coordinate marginals and Pearson correlation \(1/\sqrt{10}\). Optimal classification error using only \(h\) can take any value in the sharp range \([0,3/8]\). At the two extremes the fixed sign head's error *falls* from \(1/2\) to \(3/8\), even as the best possible head gets worse.
- **Sampling and relaxation.** Twenty midpoint samples see no absolute-loss failure at \(r=101/100\), with true probability \(1/101\). At \(r=99/100\), letting either label use the full marginal score range invents a failure excluded by the lawful slices.
- **Feature and readout interventions.** Retaining \(\operatorname{ReLU}(b+1)\) in the second unit and using it gives zero loss. Keeping the first-coordinate head after retaining this feature leaves the original losses. On the collision-free four-point law the best affine classifier still makes one error out of four. A nonlinear head gets all four right.
- **Near collisions.** For \(r=99/100\) the closest opposite labels are \(1/50\) apart. A 50-Lipschitz head has best worst absolute error \(1/2\), and a 100-Lipschitz head attains zero.

## Reproduce

From the repository root with Python 3.10 or later.

```sh
topic=research/representation-collisions
temp_dir=$(mktemp -d)
python3 -B "$topic/certify.py" check "$topic/certificates.json"
python3 -B "$topic/certify.py" generate "$temp_dir/certificates.json"
cmp "$topic/certificates.json" "$temp_dir/certificates.json"
python3 -B "$topic/metrics.py" > "$temp_dir/metrics.json"
cmp "$topic/metrics.json" "$temp_dir/metrics.json"
lake env lean -DwarningAsError=true "$topic/RepresentationCollisions.lean"
```

The bundle covers 46 queries, with 25 certified witnesses and 21 certified exclusions. The checker reconstructs the queries and replays the exact width-two certificates independently of their producer. Population probabilities are exact interval or atomic calculations. Lean checks the pairwise error bounds, the sharp radius threshold, the retained-feature statements, and the four-point arithmetic upper bound. The note proves the full distributional and Lipschitz statements. [Certificates](certificates.json) · [Population metrics](metrics.json) · [Lean](RepresentationCollisions.lean)

The short literature check connects this example to downstream accuracy limits for invariant and robust representations and to exact ReLU reachability. The contribution here is the controlled comparison of support, population law, and readout in this synthetic model. A next empirical question is whether the same separation appears in a fixed trained encoder when evaluation law is held constant and linear, bounded nonlinear, and unrestricted probes are compared against cross-label feature distances. [Zhao et al.](https://proceedings.mlr.press/v97/zhao19a.html) · [Zhu et al.](https://proceedings.mlr.press/v119/zhu20e.html) · [Xiang et al.](https://arxiv.org/abs/1712.08163)
