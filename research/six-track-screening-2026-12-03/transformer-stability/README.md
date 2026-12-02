# Shared-input two-head attention with post-LayerNorm margins

English · [繁體中文](README.zh-TW.md)

In one two-head cross-attention block with a shared perturbation
$t\in[-1,1]$, both final logit margins for class 0 are strictly greater
than $1/20$. The guarantee keeps the residual, the variance term, and
$\epsilon=1/16$ in LayerNorm. The Cartesian product of the exact
per-head ranges contains an apparent losing point, so individual head
intervals alone cannot prove the same claim. Setting just the second
key projection to zero gives an actual losing point within the original
input domain. [Working note](note.pdf) · [Lean 4](PostNormAttention.lean) ·
[Certificate](certificate.json) · [Exact check results](results.json)

## Model and guarantee

The query is $q=(1/4,0,1/16)$. The two memory vectors are $(t,1,0)$
and $(0,0,0)$. Each head has scalar query $4q_0=1$ and scalar values
from memory coordinate 1. The first keys use memory coordinate 0,
and the second keys multiply that coordinate by $a\in[1,2]$. The
two scaled dot-product logits are therefore $(t,0)$ and $(at,0)$,
with head dimension one. The head outputs are $\sigma(t)$ and
$\sigma(at)$, with $\sigma(s)=1/(1+e^{-s})$.
The output projection adds $(\sigma(t)-\sigma(at),0,0)$ to $q$.

Write $x=(z,0,1/16)$ for the residual vector, with
$z=1/4+\sigma(t)-\sigma(at)$. The classifier is the identity on
the normalized vector
\[
  \ell_i=\frac{x_i-\operatorname{mean}(x)}
                 {\sqrt{\operatorname{Var}(x)+1/16}}.
\]
Variance is the population variance of the three coordinates, and the
LayerNorm gain and bias are one and zero. The certificate proves
$\ell_0-\ell_1>1/20$ and $\ell_0-\ell_2>1/20$ simultaneously. It also
allows an extra additive vector after attention and the residual,
before LayerNorm, with each coordinate bounded by $1/1000$ in absolute
value. That extra vector may depend on the same $t$ and $a$.

The algebra uses $d=2\sigma(t)-1$ and $u=|d|\le1$. The exact doubling
identity is
\[
  \sigma(2t)-\sigma(t)=\frac{d(1-d^2)}{2(1+d^2)} .
\]
The bound $1/6$ on its absolute value follows from
$1+u^2-3u+3u^3=(1-2u)^2+u((1-u)^3+u^3)\ge0$.
Monotonicity places $\sigma(at)$ between the two endpoints even for
negative $t$. Thus the shared argument proves the bound for all real
$t$, and the specified input box is needed to describe the comparison.
The LayerNorm numerator of a pairwise difference is simply $x_0-x_j$.
With no additive perturbation, its two lower bounds are $1/12$
and $1/48$. The squared denominator is at most $841/6912$, from
$\operatorname{Var}(x)\le\operatorname{mean}(x_i^2)$. With the
additive perturbation, those bounds are $61/750$, $113/6000$, and
$13175233/108000000$ respectively. In both cases each positive lower
bound squared exceeds $(1/20)^2$ times the upper bound on the squared
denominator. This checks a real square root through a squared
inequality, using rational bounds only.

## Distinct failure cases

| Query | Outcome |
| --- | --- |
| Shared $t\in[-1,1]$, $a\in[1,2]$ and optional additive branch | Both competing logit gaps are strictly above $1/20$. |
| Product of the head ranges with $a=2$ and no additive branch | The first head attains $\sigma(-1)$ and the second attains $\sigma(2)$ separately. Their combination in the product makes class 0 lose to class 1. The independent abstraction is inconclusive for the shared-input model. |
| Single key edit $a=0$ and $t=-7/8$ | The model itself loses class 0 to class 2 with no additive branch. The degree-three exponential sum already gives $e^{7/8}>7/3$. It implies $z<1/20<1/16$. |

The checker independently verifies two polynomial identities,
the inequalities for the full shared-margin claim, and the signs of
both negative-case numerators. It bounds exponentials in the negative
cases with a rational Taylor sum and a geometric tail. A positive
LayerNorm denominator preserves their sign. Lean proves the fixed
fixture over the reals, including the actual and relaxed losing
comparisons.

## Scope compared with prior work

The repository's existing activation certificates handle binary
softmax identities. CoupledAttention adds within-head shared-logit
algebra, graph certificates and Taylor bounds. This example composes
two distinct heads with a residual and
the variance in post-LayerNorm. [ActivationCertificates](../../verification-representations/neural/ActivationCertificates.lean) ·
[CoupledAttention](../../verification-representations/neural/coupled-attention/README.md)

Transformer verification and standard LayerNorm verification are
already studied. Shi et al. develop shared-input linear relaxations for
self-attention and study full LayerNorm in Appendix E. Bonaert et al.
track dependency with multi-norm zonotopes and report standard
LayerNorm experiments in §6.6. Wei et al. derive softmax convex and
concave bounds for robustness verification. The comparison here uses
a single whole-domain Cartesian product. Shared abstractions and
subdivision are separate baselines. [Shi et al.](https://arxiv.org/abs/2002.06622) ·
[Bonaert et al.](https://doi.org/10.1145/3453483.3454056) ·
[Wei et al.](https://proceedings.mlr.press/v206/wei23c.html)

The proof covers the indicated continuous key-scale range in one step
and any simultaneous second edit at the bounded additive interface.
Additional nonlinear layers, general classifier weights, and arbitrary
attention projections need their own propagated numerator and
denominator bounds. This fixture uses exact-real semantics and a
hand-constructed block.

## Replay

From the repository root with Python 3.10 or newer and the repository's Lean
4.19.0 toolchain with mathlib artifacts available:

~~~sh
topic=research/six-track-screening-2026-12-03/transformer-stability
python3 -B "$topic/check.py" "$topic/certificate.json" --self-test
lake env lean -DwarningAsError=true "$topic/PostNormAttention.lean"
~~~

The checker rejects six invalid variants, including an enlarged
margin, zero epsilon, an enlarged additive branch and a false edited
witness. Compare the deterministic stdout to [results.json](results.json).
