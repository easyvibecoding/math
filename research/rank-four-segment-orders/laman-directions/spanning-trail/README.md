# A spanning block trail with two cubic supports

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Exact results](results.json) · [Independent review](REVIEW.md)

Consider a carrier with exactly two cubic supports and all other supports quartic. If the prescribed block occurrences form one path and one closed trail visiting every support, the profile is realizable whenever there are at least seven supports. The theorem places no edge-connectivity requirement. The known five- and six-support negative classes remain exact in this scope.

A two- or three-contact cut opens both restrictions into paths. With larger cuts, a mixed shortcut merges the path and closed trail, while consecutive blocked shortcuts force a squared path in the original graph. A four-contact terminal triangle or a cycle square minus one distance-two edge completes the remaining cases.

The replay constructs 28 exact layouts through 31 supports and checks 48,440 literal point–segment pairs. A separate six-support control adds 276 checks and demonstrates a realizable profile with no feasible cubic shortcut. The coverage checks 1,701 small catalogue profiles. Lean checks the cut arithmetic and slot bounds. The reduction and geometric lifts are written proofs.

## Reproduction

The archived run used Python 3.15.2 and Lean 4.19.0 on macOS arm64. Run from the repository root.

~~~sh
dir=research/rank-four-segment-orders/laman-directions/spanning-trail
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/SpanningTrail.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~
