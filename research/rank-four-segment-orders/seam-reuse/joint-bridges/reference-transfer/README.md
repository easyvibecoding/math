# Transferring oriented sides between rank-four references

English · [繁體中文](README.zh-TW.md) · [Local paper](paper.pdf) · [TeX](paper.tex) · [Previous side-transmission construction](../side-transmission/README.md) · [Comparing sides on separate references](../side-comparison/README.md)

The old open hypergraph has three degree-one vertices, `D,V,W`. Its baseline `Z` uses all four contacts. A new reference through `D,W` can be added without changing any old segment. In two rational realizations of the same small intercept branch, `V,AZ` are on opposite sides of this new reference in one realization and on the same side in the other. The large branch always puts them on the same side. The old `AZ` is already degree two. Removing the old contact `U` also loses the original side constraint.

## A port that renews

A port is a split reference with one pivot and one anchor in separate blocks, their same two private points, and one degree-one signal off the reference. A carrier meets both the old and new references. It puts its two reference anchors in one block and both signals in the other. Direct each reference from its pivot block to its anchor block. Every legal drawing preserves the oriented sign of the signal through the relay. Every legal input drawing can extend, with all old points fixed and with trimming of the two input hulls allowed. The new reference has the same open port. There are eight added vertices and four added hyperedges per relay.

Using the old exposed `V` as the signal and the new `DW` as the reference, the exact replay checks two successive attachments and preserves all old segment endpoints. The whole hypergraph reaches 35 vertices and 18 segments. Both signs are demonstrated.

## Paired output

Two tracks can leave a common reference, pass through separate references, and finish at a common new reference. The 34-point, 16-segment witness exists for both same-side and opposite-side states, and the comparison is preserved in every legal drawing of the incidence template. The common output uses all four contact slots. The variant that leaves the references separate is repeatable as a pair of oriented ports, and two further pairwise attachments were verified in each mode.

A further exact example has two parallel input references and both signals between them. With that geometry fixed, they cannot feed a common output in this template, even though both input ports are open. Thus arbitrary common reunion remains distinct from the universal single-port and separated-pair extension theorems. The [general recognition problem](https://arxiv.org/html/2411.13985v4#S7) remains open.

## Replay

From the repository root.

```sh
dir=research/rank-four-segment-orders/seam-reuse/joint-bridges/reference-transfer
python3 -B "$dir/replay.py" > /tmp/rank-four-reference-transfer.json
cmp "$dir/results.json" /tmp/rank-four-reference-transfer.json
lake env lean -DwarningAsError=true "$dir/ReferenceTransfer.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

[Results](results.json) include exact vertex and segment maps, old and new oriented areas, and the budgets of the actual attachments. [Lean](ReferenceTransfer.lean) checks the area transport and composition, the adapter calculations and the fixed-geometry common-output obstruction. The paper proves which hypotheses follow from literal incidence and which old geometry can be preserved.
