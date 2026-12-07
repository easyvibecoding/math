# Adjacent cubic supports with four distinct neighbours

English · [繁體中文](README.zh-TW.md) · [Local PDF](paper.pdf) · [TeX](paper.tex) · [Triangle deletion](../cubic-triangles/README.md)

Fix the retained lines and marked contacts. If two adjacent cubic supports have four distinct retained neighbours, each new support admits its mutual contact in a union of at most 48 open convex polygons. The two supports can be restored exactly when one polygon from each side has a common point. The polygons handle bounded and unbounded open windows, all singleton choices, and rational reconstruction. Their strict affine feasibility can be decided by eliminating one of the two coordinates.

With two mutual singletons, projective direction intervals give a position-independent condition for four oriented rays. Intersecting intervals guarantee an extension in any generic placement. Disjoint intervals admit a placement with no extension. In the latter construction each line stays in a narrow cone beyond either remote contact, and the two cones exclude every candidate exterior on both lines.

The replay checks an exact three-connected, triangle-free, fourteen-support carrier with the original block prescription. One frozen drawing has no extension in all 64 affine branches and has a separate cone proof. Changing the retained layout with the same ray directions and same blocks allows a 34-point, 20-segment drawing. The dot-product read-back checks 1,480 point-segment pairs. Eighteen normalized controls check singleton choices, strict boundaries, and windows crossing zero. Lean 4 checks the finite-bound criterion, reciprocal identities and scalar cone certificate.

A projective change with positive denominator on all old marks preserves the negative example. The rational chart with denominator `1+8y/3` cuts eight old rim segments yet preserves the reduced carrier once its literal hulls are rebuilt. It extends to the original hypergraph with mutual mark `(2,9/56)`. The paper also gives a general repair when crossing one direction mark at infinity leaves both nearby reduced layouts legal.

A frame whose four sides are protected within-block intervals prevents every projective repair of a specified retained drawing. The eight direction marks lie strictly inside the frame. A different retained geometry of the same 22-support carrier yields a 58-point, 32-segment drawing.

The fixed-layout test can rule out a particular placement while the original instance remains realizable. General recognition must account for movements of the entire background. [Dobler et al., Section 7](https://arxiv.org/html/2411.13985v4#S7)

## Reproduce

~~~sh
dir=research/rank-four-segment-orders/adjacent-cubic-pairs
python3 -B "$dir/replay.py" > /tmp/rank-four-adjacent-cubic-pairs.json
cmp "$dir/results.json" /tmp/rank-four-adjacent-cubic-pairs.json
python3 -B "$dir/projective_replay.py" > /tmp/rank-four-adjacent-projective.json
cmp "$dir/projective-results.json" /tmp/rank-four-adjacent-projective.json
python3 -B "$dir/protected_replay.py" > /tmp/rank-four-adjacent-protected.json
cmp "$dir/protected-results.json" /tmp/rank-four-adjacent-protected.json
lake env lean -DwarningAsError=true "$dir/AdjacentCubicPairs.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~

[Exact results](results.json) · [Lean 4 file](AdjacentCubicPairs.lean) · [Exact chart replay](projective-results.json) · [Protected-frame evidence](protected-results.json)
