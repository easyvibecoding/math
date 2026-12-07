# Four-contact cuts with repeated receivers

English · [繁體中文](README.zh-TW.md) · [Local draft PDF](paper.pdf) · [TeX](paper.tex) · [Earlier four-contact gluing](../README.md)

The far-tail criterion now covers four cut contacts with up to two on each receiver. Opposite tails on a repeated support put the origin in the closed contact hull. The projectivity can keep all old marks in a positive affine chart even when an old mark lies outside that hull.

A four-contact cut with multiplicities \(2,1,1\) on both sides factors if both repeated receivers can accept their two contacts together on either tail, or if each side has one independently reversible single port. One reversible single port on a repeated side suffices against a matching side. Two such single ports on one side offer all seven point types.

The exact positive example moves a weak ray frame with an old mark below its contact hull. The far-tail failure has disjoint point types with both old layouts fixed, even allowing the repeated pair to reverse jointly. A rational unrestricted drawing of that same carrier gives the comparison. The two literal drawings use 528 membership checks.

## Replay

Run from the repository root.

~~~sh
dir=research/rank-four-segment-orders/three-contact-cuts/repeated-rays
python3 -B "$dir/replay.py" > /tmp/rank-four-repeated-rays.json
cmp "$dir/results.json" /tmp/rank-four-repeated-rays.json
lake env lean -DwarningAsError=true "$dir/RepeatedRays.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~

[Exact results](results.json) record the point-type tests and two chart controls. [Lean 4](RepeatedRays.lean) checks the reversible-port unions and the denominator calculation at the origin. The ray-type and geometric gluing arguments are written proofs. Unrestricted recognition remains open. [Dobler et al., Section 7](https://arxiv.org/html/2411.13985v4#S7)
