# Gluing same-side and opposite-side constraints at rank four

English · [繁體中文](README.zh-TW.md) · [Local paper](paper.pdf) · [TeX](paper.tex) · [Contact triangles and continuous motion](../center-motion/README.md) · [Transferring oriented sides between references](../reference-transfer/README.md)

The opposite-side piece forces `U` and `V` onto different sides of `Z` in every legal drawing. The same-side piece identifies six hyperedges across `T,A,Z`, adding only `W` on the exclusive part of `A` containing `U` and `D` on the exclusive part of `Z` containing `CZ`. Every drawing of the opposite-side piece extends to the merged 17-vertex, eight-segment hypergraph with its original geometry preserved. The original point degree stays at most two, and `U,W` are on the same side of `Z`.

An optional unsplit segment `{D,V,W}` admits an exact extension test after normalizing `Z:y=0`, `A:x+y=1` and `C:x=0`. With `TZ=(a,0)` and `CT=(0,b)`, it can be added exactly on the branch `0<b<a<1` if the original contact positions and supporting lines are fixed and the overlap points can be chosen again. The anchor must satisfy `x(V)+y(V)<x(D)<a`. The other branch `1<a<b` admits the first merge and fails this straight join.

For the closed cycle, add two new hyperedges on `B` with exclusive blocks `{D}` and `{V,W}` and a shared private pair. It forces `V,W` onto the same side of `Z` in every legal drawing. Together the relations `U≠V`, `U=W`, `V=W`, interpreted as relative side signs, make the closed instance impossible. It has 19 vertices, ten segments, rank four, and all vertices have degree two. Its contact graph and blocks are exactly the known five-line obstruction after relabeling. The split graph contains a subdivision of `K₃,₃`.

The reference support already uses four contacts in the closed carrier. The general [rank-four recognition question](https://arxiv.org/html/2411.13985v4#S7) remains open.

## Replay

From the repository root.

```sh
dir=research/rank-four-segment-orders/seam-reuse/joint-bridges/side-transmission
python3 -B "$dir/replay.py" > /tmp/rank-four-side-transmission.json
cmp "$dir/results.json" /tmp/rank-four-side-transmission.json
lake env lean -DwarningAsError=true "$dir/SideTransmission.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

[Replay output](results.json) contains exact point and segment maps for both open branches, the same-side piece, the realizable unsplit join, and the two same-side pieces without the opposite-side piece. Three additional exact witnesses each remove one of the transmitting incidences from the closed ring. It includes the literal incidence list for the closed obstruction and the subdivision certificate. [Lean](SideTransmission.lean) checks the normalized inequalities, both intercept branches, the straight-join criterion and the closed contradiction. The paper gives the passage from literal geometry to these inequalities for arbitrary legal drawings.
