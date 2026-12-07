# Continuous center motion and disconnected realizations

English · [繁體中文](README.zh-TW.md) · [Local paper](paper.pdf) · [TeX](paper.tex) · [Previous four-cycle construction](../four-cycle/README.md) · [Gluing same-side and opposite-side constraints](../side-transmission/README.md)

The two archived realizations with opposite signs of `y(QX)` have identical labelled point–segment incidences. They also use the same two axes, both segment hulls on `Z`, and nine identical point coordinates. They cannot be continuously joined, even if every support may move. The triangles on `Q,S,Z` and `G,H,Z` force `QX` and `GH` off the support `Z`. Their same-side or opposite-side relation gives a continuous sign invariant that also survives affine reflection. With the two archived layouts, this proves disconnection for every one of the 256 four-cycle prescriptions.

For the fully split instance with each new port as its singleton, a different continuous deformation changes the ordered-center condition. Move `P,Q,R,S,X` together, with the other supporting lines fixed in this construction. The overlap points follow their gap endpoints. The same 76 points and 40 segments preserve all orders and literal incidences. At `t=20/21`, the two center heights both equal `5/7`. Beyond that point `y(PX)<y(QX)`, while the other upper-sign and center conditions stay valid. The ordinate `y(QX)` stays positive. `RW` moves from `x=-1/100` to `x=-23/4500`.

On the fixed original `A,B,P,Q` supports a horizontal `X` would require incompatible bounds on its height, in either orientation of the marked order. The fixed-`RW` rotation similarly gives `x(PR)=-9/460` and violates its block. These controls explain why the exhibited motion changes several center lines.

## Replay

From the repository root.

```sh
dir=research/rank-four-segment-orders/seam-reuse/joint-bridges/center-motion
python3 -B "$dir/replay.py" > /tmp/rank-four-center-motion-results.json
cmp "$dir/results.json" /tmp/rank-four-center-motion-results.json
lake env lean -DwarningAsError=true "$dir/CenterMotion.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

The [replay output](results.json) includes complete rational segment maps at the equality and at the new endpoint. Its Bernstein certificate covers all real parameters in `[0,1]` and all 2,888 forbidden point–segment incidences. Prior coverage is invoked for the 256 disconnection conclusions, and this replay checks the two archived exemplars. [Lean](CenterMotion.lean) checks the contact-triangle and sign arguments, the fixed-neighbor obstruction, and the exact height identity. The affirmative motion concerns the one specified split. The carrier is non-split-planar, and the [general recognition question](https://arxiv.org/html/2411.13985v4#S7) remains open. Local verification used macOS arm64, Python 3.12.8 and Lean 4.19.0.
