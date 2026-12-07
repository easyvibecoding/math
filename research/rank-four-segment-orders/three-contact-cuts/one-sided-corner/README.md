# A one-sided virtual corner for four-contact cuts

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Independent review](REVIEW.md) · [Exact controls](results.json)

At a four-contact matching cut, a generic drawing of one restriction can be joined to a drawing of the other restriction with just one compatible virtual mark. A positive projective chart puts two incoming marks close to that corner and sends the other two to chosen receiving points. The corner may be a new contact or a marked crossing already compatible with both waiting positions.

A combinatorial application uses two block paths on the augmented side, with waiting blocks at endpoints of different paths on an unmarked pair of supports. The other side may be any \((2,2)\)-sparse restriction. The general recognition problem remains open.

The replay checks 11,088 literal point–segment pairs across four rational drawings. Two have a complete \(K_4\) source and therefore lack any source pair of unused supports. Lean checks the moving anchor identity and positivity at a point and along a segment. The written proof supplies the gluing argument.

From the repository root run

~~~sh
dir=research/rank-four-segment-orders/three-contact-cuts/one-sided-corner
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/OneSidedCorner.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~
