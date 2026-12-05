# Research follow-ups B–F

English · [繁體中文](README.zh-TW.md) · [Historical Zenodo snapshot](https://doi.org/10.5281/zenodo.24766929)

Five working notes from the December 2026 research round. Each topic
includes its own scope, proof, exact replay and Lean 4 coverage.

| Track | Result and scope | Artifacts |
| --- | --- | --- |
| B · Attention | On the fixed two-head model with two LayerNorms, the sharp additive edit threshold is in \((0.21068,0.21069)\). | [Proof and replay](transformer/README.md) · [PDF](transformer/note.pdf) · [DOI](https://doi.org/10.5281/zenodo.24766934) |
| C · Gram cycles | A rational circle mesh brackets the minimum entrywise change needed for rank-two PSD cycle completion within the requested additive tolerance. | [Proof and replay](gram/README.md) · [PDF](gram/note.pdf) · [DOI](https://doi.org/10.5281/zenodo.24855405) |
| D · Qutrit contexts | In the fixed 165-ray, 130-context menu, a basis-only contradiction requires at least 50 contexts and 69 used rays. Three labeled lineages attain both minima. | [Proof and replay](qutrit/README.md) · [PDF](qutrit/note.pdf) · [DOI](https://doi.org/10.5281/zenodo.24855418) |
| E · Sparse responses | On a public planar graph family, every distance or forest-weight answer is independent of hidden weights below \(k\) deletions. At budget \(k\), the family of query answers recovers all hidden weights. The construction also gives exact additive coding bounds through \(2k-1\) failures. | [Proof and replay](sparse/README.md) · [PDF](sparse/note.pdf) · [DOI](https://doi.org/10.5281/zenodo.24766938) |
| F · Craig scale derivatives | Under the stated fixed-original-torus comparator and patch assumptions, the tabulated complex radii preserve the fine-level bounds for each fixed coupling derivative, and the full sum has a possibly smaller common radius. | [Proof and replay](craig/README.md) · [PDF](craig/note.pdf) · [DOI](https://doi.org/10.5281/zenodo.24854225) |

## Run the exact checks

From the repository root with Python 3.10 or later and the pinned
Lean/mathlib environment:

~~~sh
base=research/six-track-followups-2026-12-03
python3 -B "$base/transformer/check.py" --check "$base/transformer/results.json"
python3 -B "$base/gram/verify.py" --check "$base/gram/verification.json"
python3 -B "$base/qutrit/check.py" --check "$base/qutrit/certificate.json"
python3 -B "$base/sparse/verify.py" --check "$base/sparse/results.json"
python3 -B "$base/craig/check.py" --check "$base/craig/evidence.json"

for proof in transformer/TwoNormalizations.lean gram/CircleMesh.lean \
  qutrit/ContextBudget.lean sparse/FailureDepth.lean craig/CouplingTube.lean
do
  lake env lean -DwarningAsError=true "$base/$proof" || exit
done
~~~

The qutrit executable reads its menu from the accompanying
[earlier exact reconstruction](../six-track-screening-2026-12-03/qutrit-contexts/README.md).
The earlier [attention fixture](../six-track-screening-2026-12-03/transformer-stability/README.md),
[sparse response bounds](../six-track-screening-2026-12-03/sparse-representations/README.md),
and [Craig scale audit](../six-track-screening-2026-12-03/craig-scale/README.md)
give the other directly referenced starting points.
