# A sharp edit threshold after two LayerNorms

English · [繁體中文](README.zh-TW.md) · [Zenodo collection DOI](https://doi.org/10.5281/zenodo.24756519)

The [two-head fixture](../../six-track-screening-2026-12-03/transformer-stability/README.md)
extends through a second residual sublayer and a second LayerNorm. A
single additive edit \(\kappa\) has a sharp strict-classification threshold
\(\kappa_*\in(0.21068,0.21069)\). At \(\kappa=1/5\), both final logit
margins exceed \(1/78\). An interval product using the exact first-layer
numerator and denominator ranges contains a spurious losing point.
[Working note](note.pdf) · [Lean 4](TwoNormalizations.lean) · [Exact certificate](results.json)

## Fixture and sharp threshold

Use \(|t|\le1\), \(1\le a\le2\), and \(z=1/4+\sigma(t)-\sigma(at)\)
for the shared-input cross-attention residual \((z,0,c)\), where
\(\sigma(t)=e^t/(1+e^t)\) and \(c=1/16\). Both LayerNorms use population
variance, gain one, bias zero and \(\epsilon=1/16\).

After the first LayerNorm, let the normalized triple be \(y\). The second
residual maps \(y\) to
\[
  \left(y_0,\frac{3y_1+y_2}{4},\frac{y_1+3y_2}{4}+\kappa\right).
\]
The linear residual branch itself is \((0,(y_2-y_1)/4,(y_1-y_2)/4)\).
This can also be implemented by a width-six ReLU feed-forward sublayer
using positive and negative coordinate parts. The additive edit is at
its last coordinate, before the second LayerNorm. Final logits are
the normalized vector.

Write \(r(z)=\sqrt{(2/9)(z^2-cz+c^2)+1/16}\) and \(d=3/64\).
The mixing matrix preserves constant vectors. A common shift of
the pre-normalization coordinates leaves the second LayerNorm invariant.
Its input can therefore be represented by
\((z/r(z),c/(4r(z)), d/r(z)+\kappa)\).
In the two final logit differences, the shared second mean drops out
and the denominator is positive. The competitor-2 numerator is
\[
  \phi(z)-\kappa,\qquad \phi(z)=(z-d)/r(z).
\]
The competitor-1 numerator is positive everywhere and exceeds the
competitor-2 numerator for \(\kappa\ge0\).

For \(s\in[0,1]\), put \(u=2\sigma(s)-1\). Then \(u\in[0,7/15]\),
using \(e<11/4\). The doubling difference equals
\[
 g(u)=\frac{u(1-u^2)}{2(1+u^2)}.
\]
For \(0\le u\le v\le7/15\), the numerator of \(g(v)-g(u)\)
after using the common denominator \(2(1+v^2)(1+u^2)\) is
\[
 (v-u)(1-(u+v)^2-(uv)^2)\ge0.
\]
Monotonicity in the second key scale and symmetry in \(t\) give
the exact endpoints \(z_* = 1/4+\sigma(1)-\sigma(2)\) and
\(1/2-z_*\), attained at \((t,a)=(1,2)\) and \((-1,2)\).

For \(w=z-d\),
\[
 r(z)^2=\frac29w^2+\frac1{144}w+\frac{1165}{18432}.
\]
Writing this polynomial as \(P(w)=A w^2+B w+C\), one has
\[
 v^2P(u)-u^2P(v)=(v-u)(Buv+C(u+v)).
\]
This proves monotonicity of \(w/\sqrt{P(w)}\) for \(w\ge0\) by
squaring. Since \(z_*>1/10>d\), the sharp threshold is
\(\kappa_*=\phi(z_*)\). Both final margins are strictly positive for
every shared input exactly when \(\kappa<\kappa_*\).
The endpoint ties at equality and strictly loses to competitor 2
above it. In particular, \(\kappa=11/50\) gives a true flip.

## Quantitative margin and interval failure

For \(0\le\kappa\le1/5\) the bound \(r(1/10)<51/200\) gives
\(\phi(z)>5/24\). The first-layer variance is at most
\(\operatorname{Var}(2/5,0,c)\), so after the first LayerNorm it is at
most \(17/50\). The competitor mixing decreases variance by
\(c^2/(8r(z)^2)\). The shift \(\kappa\) adds \(2\kappa^2/9\) and a
cross term \(2\kappa(5c/4-z)/(9r(z))\le0\). The second denominator
is thus less than \(13/20\). The final margins exceed
\((5/24-1/5)/(13/20)=1/78\).

The exact numerator minimum \(z_*-d\) and exact denominator maximum
\(r(1/2-z_*)\) come from opposite endpoints. Pair them in their
Cartesian product. The ratio is below \(1/5\), so this enclosure
contains a losing numerator after the edit. The real joint model
retains the proved margin. This comparison uses a single
whole-domain product enclosure.

## Evidence and scope

Lean checks the composed model identity, the sharp strict threshold,
the tie and flip implications, the uniform quantitative margin,
and the interval-product failure. The Python checker independently
replays the rational inequalities using a Taylor enclosure for \(e\)
and integer square-root enclosures. The result concerns the declared
real-arithmetic fixture. Transformer verification and dependency-aware
abstractions were already studied in earlier work. This example adds
an attained threshold and a correlation counterexample specifically
across two actual normalization layers. [Shi et al., Appendix E](https://arxiv.org/abs/2002.06622) ·
[Bonaert et al., §6.6](https://www.sri.inf.ethz.ch/publications/bonaert2021transformers)

~~~sh
topic=research/six-track-followups-2026-12-03/transformer
python3 -B "$topic/check.py" --check "$topic/results.json"
lake env lean -DwarningAsError=true "$topic/TwoNormalizations.lean"
~~~
