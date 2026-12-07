# A six-contact obstruction to gluing fixed segment layouts

English · [繁體中文](README.zh-TW.md) · [Local draft PDF](paper.pdf) · [TeX](paper.tex) · [Contact cuts](../README.md)

Fix six receiving supports and two old marks on each. Three new supports form a marked triangle and each has two prescribed contacts with the receivers. No extension can satisfy all six. Every five-contact restriction extends with the same fixed receivers. A slope and intercept comparison proves failure for every choice of the three new lines, without a far-tail assumption on them. The original carrier has a rational drawing when all lines can move.

For exact rays, a projective match with a common denominator sign at the source origin and source points can be replaced by an affine match. Rescaling the source ray parameters preserves orders on individual rays. A transverse match then lifts for sufficiently large translations at the fixed receiving lines. The exact ray problem has only six real unknowns, giving polynomial-time decision for fixed rational directions and strict radial orders.

The [exact replay](results.json) verifies the ray maps, the six positive deletions and the fully movable carrier. It checks 10,530 literal point–segment pairs. [Lean 4](LargeRayInterfaces.lean) checks the scalar rescaling, cone, slope, intercept and intersection-height arguments. The affine gluing and the original-incidence implications are in the manuscript. General recognition remains open. [Dobler et al., Section 7](https://arxiv.org/html/2411.13985v4#S7)

~~~sh
dir=research/rank-four-segment-orders/three-contact-cuts/large-ray-interfaces
python3 -B "$dir/replay.py" > /tmp/rank-four-large-ray-interfaces.json
cmp "$dir/results.json" /tmp/rank-four-large-ray-interfaces.json
lake env lean -DwarningAsError=true "$dir/LargeRayInterfaces.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~
