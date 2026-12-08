# Polynomial-time recognition of rank-four segment representations

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Independent review](REVIEW.md) · [Recognizer](recognize.py) · [Zenodo v2](https://doi.org/10.5281/zenodo.24961301) · [Zenodo v1 archive](https://doi.org/10.5281/zenodo.24945448)

Theorem 1 gives a polynomial-time decision algorithm for the non-strict segment problem in Dobler et al., Section 7. Each hyperedge contains at most four points and each point belongs to at most two hyperedges. The output geometry uses distinct points and distinct closed straight segments with exactly the prescribed incidences. The segments may cross and overlap. Every affirmative instance admits rational coordinates. [Original problem, Section 7](https://arxiv.org/html/2411.13985v4#S7)

The reduction peels low-degree supports and separates cuts with one or two contacts. For the remaining dense carriers, cuts with three or four contacts give realizations. The last four-cut cases use exact placements of four ports in the four- and five-support shores. Larger cuts use the quartic classification and the one-contact deletion theorem.

## Run the decision

Create a JSON file with `vertex_count` and `edges`, indexing points from zero. For example, `{"vertex_count": 3, "edges": [[0, 1], [1, 2]]}` is affirmative.

~~~sh
dir=research/rank-four-segment-orders/three-contact-cuts/pairing-caps
python3 -B "$dir/recognize.py" input.json
~~~

The output gives the Boolean decision and the selected proof branch. The program does not output coordinates. For an explicit contact carrier, pass `--carrier` with an array of supports, formatted as one block for a free support or two blocks for a prescribed split. Each contact is listed at both ends.

## Replay

~~~sh
dir=research/rank-four-segment-orders/three-contact-cuts/pairing-caps
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/deletion.json"
cmp "$dir/results.json" "$out/deletion.json"
python3 -B "$dir/small_boundary.py" > "$out/small.json"
cmp "$dir/small-results.json" "$out/small.json"
python3 -B "$dir/repeated_controls.py" > "$out/repeated.json"
cmp "$dir/repeated-results.json" "$out/repeated.json"
python3 -B "$dir/small_port_types.py" > "$out/ports.json"
cmp "$dir/port-results.json" "$out/ports.json"
python3 -B "$dir/recognition_replay.py" > "$out/decision.json"
cmp "$dir/recognition-results.json" "$out/decision.json"
python3 -B "$dir/pdf-review/check_ports.py" "$dir/port-certificates.json" --negative-controls > "$out/checked-ports.json"
cmp "$dir/pdf-review/port-results.json" "$out/checked-ports.json"
python3 -B "$dir/pdf-review/check_ray_coverage.py" "$dir/port-certificates.json" > "$out/checked-rays.json"
cmp "$dir/pdf-review/ray-results.json" "$out/checked-rays.json"
lake env lean -DwarningAsError=true "$dir/PairingCaps.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~

The exact checks include 2,226 rational port placements and 1,944 small carrier profiles before and after relabeling. Lean 4 verifies cut parity and positivity of the affine denominator on a segment. The general recognition theorem uses the written geometric proof and the finite certificates. The polynomial bound is for decision; the coordinate bit lengths of all affirmative constructions are open.
