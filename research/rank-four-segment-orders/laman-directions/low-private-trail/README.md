# Recognition when essential cuts have at least six contacts

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Exact results](results.json) · [Independent review](REVIEW.md)

Every profile on a connected simple four-regular carrier with essential cut size at least six can be decided in polynomial time. An essential cut has at least two supports on each shore. Every affirmative profile has a rational realization with the original marked incidences. A free support always permits a realization in this class.

The new two-trail proof deals with a doubled cycle or four-parallel quotient facing a simple cycle or one private support. A weighted shift succeeds unless its mixed pair is a strip. The placement of those strips then gives a cycle-square decision, a reversible shortening or a fixed exact base. A corollary covers two cubic supports with essential cut size at least five when at least one support is free.

The five rational layouts verify 2,696 literal point–segment pairs. The replay also checks the seven-support sign refutation and the two changes of pairing at a free support. Lean formalizes the bridge intersection formula and the strict comparison of its two taps. The recognition theorem is a written proof. The unrestricted problem and a bit-length bound for all constructed layouts remain open.

~~~sh
dir=research/rank-four-segment-orders/laman-directions/low-private-trail
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/LowPrivateTrail.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~
