# Cyclic pairs of supports in alternating directions

English · [繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [TeX](paper.tex)

Theorem 1 gives polynomial-time rational constructions on unbounded even cycles of two-line layers. The two mixed splits in a layer, when both are present, must have the same bit. All lengths of at least eight are covered when the labels can be chosen to match the mixed pairings. From length ten, a single pair of slightly nonparallel supports handles an incompatible parity if some layer has two nonmixed rows. It also works in the case of one odd parity with no such layer, if a layer with two mixed rows on the even-sum parity neighbours a layer with one mixed row on the odd-sum parity.

The intervals for the two alternating directions are chosen independently at leading order. The first-order slopes resolve touching intervals. The second-order rotation of one pair reverses a required rail order. A separate proposition shows that some parity patterns require a nonparallel pair. The proof applies to these paired carriers. The unrestricted rank-four recognition problem remains open.

## Replay

From the repository root with Python 3 and Lean 4.19.0:

~~~sh
dir=research/rank-four-segment-orders/two-separator/strip-rings
python3 -B "$dir/replay.py" | diff -u "$dir/results.json" -
lake env lean -DwarningAsError=true "$dir/StripRings.lean"
bash scripts/build-papers.sh /tmp/math-strip-rings "$dir/paper.tex"
~~~

The JSON records the rational lines for the literal examples and the separate interval, slope, and shift checks through band-cycle size seven. Lean checks the intersection formula, the first-order touch signs and the gap orientation. The all-length construction and the generic decoding are proved in the paper. The PDF-only audit covers all three alternatives of Theorem 1 and independently checked exact instances.
