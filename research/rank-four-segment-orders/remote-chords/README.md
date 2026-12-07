# Remote chords and four-support deletion at rank four

English · [繁體中文](README.zh-TW.md) · [Local PDF](paper.pdf) · [TeX](paper.tex) · [One-sided insertion](../one-sided-insertion/README.md)

## Fixed background

Place `P,Q` on the common support `X` at `a,d`. The remote marks on `Y,Z` have signed heights `b,e` in the normalized triangle. The chord joining them cuts `X` at `r=b(1-e)/(b-e)`. If the mutual mark has height `y`, both anchors are obtained by one free displacement from `r`, scaled by `1/(1-y/b)` and `1/(1-y/e)`. Sign and half-line tests give an exact decision for the original blocks on `X` using at most 24 strict affine systems per block orientation. The replay compares it to the earlier interval solver on 1,920 deterministic rational cases and 36 deliberately selected threshold cases.

The twelve-support obstruction has `b,e>2`, `a<1`, `d>1/2`, and `a<d`, with the mutual mark the singleton on both incoming supports. Its remote chord forces either `d<r<−1` or `a>r>2`. This excludes literal insertions in the frozen background, even with equal remote heights treated separately. Translating only `W` to move `XW` from `1/2` to `−2` lets the same original block prescription extend. A second control keeps the background and changes the two singleton choices. The exact movable-`W` threshold for these frozen remaining supports is `XW<−1` as long as `XW` stays in the lower block.

## Free background

Delete `P,Q,X,W` when the complete neighbour lists are `P:{X,Y,Q}`, `Q:{X,Z,P}`, `X:{P,Q,Z,W}`, and `W:{X,C,F}` with `C,F` distinct retained supports. Choose `X` through distant marks on the admissible rays of `Y,Z`. The leading oriented area is the same for any fixed pair of points, so `WC,WF` can stay on one side of `X` when `WX` is the singleton. A one-sided pair insertion then restores `P,Q`. This is a deletion equivalence for all block prescriptions and does not require a marked `CF`. The entire earlier modified prism family is therefore realizable. The twelve-support exact lift includes two common singletons at `P,Q`, singleton `WX`, and windows at `C,F` excluding their old geometric corner.

When `W` is retained and accepts either far tail, the proof only deletes `P,Q,X`. With a single prescribed tail, reaching all three rays has an exact linear test and can fail on three nonconcurrent supports. The [triangle deletion follow-up](../cubic-triangles/README.md) bypasses that transversal and deletes the triangle for any retained layout. [Dobler et al., Section 7](https://arxiv.org/html/2411.13985v4#S7)

## Reproduce

The exact replay runs with Python 3.12 or later and the standard library. Lean 4.19.0 checks the locality identities, the fixed obstruction and the far-line leading sign. The incidence lifting and deletion reduction are proved in the PDF.

```sh
dir=research/rank-four-segment-orders/remote-chords
python3 -B "$dir/replay.py" > /tmp/rank-four-remote-chords.json
cmp "$dir/results.json" /tmp/rank-four-remote-chords.json
lake env lean -DwarningAsError=true "$dir/RemoteChords.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

[Exact results](results.json) · [Lean proof](RemoteChords.lean)
