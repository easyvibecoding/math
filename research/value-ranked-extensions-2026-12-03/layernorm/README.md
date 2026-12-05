# Exact token-order certificates through post-LayerNorm mixing

[繁體中文](README.zh-TW.md) · [Working note PDF](note.pdf) · [TeX source](note.tex) · [Zenodo v1](https://doi.org/10.5281/zenodo.24851175)

An ordered set of token coefficients can be verified across arbitrarily many cross-token mixing blocks using prefix sums and signed rational comparisons. The tokens can have different LayerNorm denominators. The certificate applies when each token's centered preactivation stays on a chosen line after the affine mixing. The eight-block example certifies both gaps to competing tokens even though the product of their exact marginal ranges admits a negative gap.

## Exact affine-prefix criterion

Write \(P_i y=y-\operatorname{mean}(y)\mathbf 1\) for centering in token \(i\), and choose a centered direction \(u_i\) with mean square one. Represent the input to an affine mixing stage as

\[
X_k=\beta_k+v_k z_k,\qquad
P_iY_i=u_i\bigg(b_i+\sum_{k=1}^n M_{ik}z_k\bigg)=u_i A_i(z).
\]

The second identity is the structural hypothesis. For a specified affine map, compare the constant and all the \(z_k\) coefficients to verify it. Cross-token coefficients may be nonzero and can have either sign. Scalar output states after LayerNorm are

\[
z_i'=\frac{A_i(z)}{\sqrt{\epsilon_i+A_i(z)^2}}
    =\phi\!\left(\frac{A_i(z)}{\sqrt{\epsilon_i}}\right),
\qquad
\phi(t)=\frac{t}{\sqrt{1+t^2}},\qquad \epsilon_i>0 .
\]

Each token output has the same form for the next stage with its own new \(\beta_i\) and \(v_i=D_i u_i\), where \(D_i\) is its diagonal gain. All biases in the affine mixing and in LayerNorm can be absorbed into the displayed affine model when the centered preactivation identity holds. The \(\epsilon_i\), affine maps, offsets, and chosen lines may vary by stage.

Let \(K=\{1\ge z_1\ge\cdots\ge z_n\ge0\}\), and let \(v^{(k)}\) have its first \(k\) entries one and the others zero. A block maps all of \(K\) into \(K\) **if and only if**, for every \(k=0,\ldots,n\),

\[
\frac{A_1(v^{(k)})}{\sqrt{\epsilon_1}}\ge\cdots\ge
\frac{A_n(v^{(k)})}{\sqrt{\epsilon_n}}\ge0 .
\]

Indeed, \(\phi\) is strictly increasing, sends zero to zero and lies below one. The target order and nonnegativity reduce to affine inequalities on the scaled preactivations. The ordered set \(K\) is precisely the convex hull of the prefix vertices. Its barycentric coordinates at \(z\) are \(1-z_1,z_1-z_2,\ldots,z_{n-1}-z_n,z_n\). Each affine inequality is therefore equivalent to its restrictions to those vertices. Updating the affine values from one prefix to the next adds a single matrix column. For rational \(M,b,\epsilon\) the layer test uses \(O(n^2)\) rational arithmetic operations and comparisons. For equal signs the normalized-input comparison uses \(a^2\epsilon_b\) and \(b^2\epsilon_a\), with reversed order for negative inputs. For opposite signs the signs decide it directly.

Composition gives the same final token order at arbitrary depth. A failed layer test refutes invariance for that layer on all of \(K\). In a deeper model it may identify an unreachable state, so a negative end-to-end decision needs an input witness or further reachability reasoning.

## Quantitative gap

Assume the kernel above passes. If every adjacent scaled preactivation gap at each prefix vertex is at least \(\delta>0\), and every scaled preactivation at each vertex is at most \(T\), those bounds extend over \(K\). Since \(\phi'(t)=(1+t^2)^{-3/2}\), every corresponding output gap is at least

\[
\delta/(1+T^2)^{3/2}\;\ge\;\delta/(1+T^2)^2.
\]

Use any certified rational upper \(T\) and lower \(\delta\). This gives a rational certificate for fixed output thresholds. A separate runtime error bound for the two readouts, when available, can be subtracted from the real-model margin.

## Input-dependent attention can preserve the same order

For two attention rows with a common finite key support and scalar values \(v_k\), let \(p_k\) be the second row's softmax weights and \(r_k=\exp(s_{1k}-s_{2k})\). The first row assigns weights \(p_k r_k/\sum_j p_jr_j\). The first weighted value minus the second is the covariance of \(r\) and \(v\) under \(p\), divided by \(\sum_jp_jr_j\). The exact identity

\[
\operatorname{Cov}_p(r,v)
=\tfrac12\sum_{k,l}p_k p_l(r_k-r_l)(v_k-v_l)
\]

shows that the gap is nonnegative whenever the score differences \(s_{1k}-s_{2k}\) and values \(v_k\) are ordered in the same direction. In particular, scores \(s_{ik}=\lambda z_i z_k\), values \(v_k=z_k\), and \(\lambda\ge0\) yield an ordered nonnegative head output on \(K\). This uses genuinely input-dependent query and key projections. The attention output is a scalar coefficient of the chosen line. It mixes across tokens because all weights are positive. The order argument also allows a common key bias, which cancels in row differences.

One can add such an ordered head to the affine part before LayerNorm. If its token-specific multipliers after division by \(\sqrt{\epsilon_i}\) are nonnegative and decreasing in token order, their products with the nonnegative ordered head output preserve the scaled order proved by the affine-prefix test. One can sum several heads with that property. This gives a sufficient condition for the true attention and LayerNorm stack at any depth. The common support matters. Mask the first query to see only the second key and the second query to see only the first key. At \(z=(1,0)\) the head outputs \((0,1)\) for any score factor, reversing the input order.

## Exact-arithmetic cases

### Eight blocks with an input-dependent head

Take the same architecture and offsets as the uniform-head example below, and replace the logits by \(z_i z_k\) at **every** block. Each attention row outputs a weighted average of the same values \(z_k\), so on \(K\) the head output is ordered and lies in \([0,1]\). The \(1/2\) residual plus \(1/2\) attention has the same properties. The offsets \((3,2,1)/512\) and increasing square-root epsilons \(1,65/64,33/32\) give a uniform positive scaled-input gap \(\delta \ge \min_i (b_i-b_{i+1})/\sqrt{\epsilon_{i+1}}\). The quantitative margin bound \(4294967296/9177896051313\) certifies both gaps above \(1/4096\).

Independent marginals still lose this conclusion. At the input \(z=(0,0,0)\), the maximum grows by at most \(3/512\) per step, so the first coordinate finishes at most \(24/512\). At \(z=(1,1,1)\), the minimum after eight steps is bounded below by \(1/\sqrt{\sum_{j=0}^8 E^j}>1/4\), with \(E=(33/32)^2\). To see this, a current minimum \(m\) guarantees that the next minimum is at least \(m/\sqrt{m^2+E}\). The product of the true coordinate ranges therefore contains a pair whose gap is below \(-1/5\).

A two-token sign control changes the score factor from \(+1\) to \(-1\). Use \(1/8\) residual, \(7/8\) attention, zero offsets, and epsilon one. At \(z=(1,0)\), the two attention outputs after the change are \(1/(1+e)<2/7\) and \(1/2\), using \(e>1+1+1/2\). The two mixed inputs are therefore below \(3/8\) and exactly \(7/16\), respectively. Strict order reversal survives the true LayerNorm. The checker bounds the final gap above by a rational number less than \(-1/25\).

### Eight blocks with a uniform attention head

Use three width-two tokens, \(u_i=(1,-1)\), and eight copies of the following block. Rescale the residual by \(1/2\) and add \(1/2\) of a uniform attention head with identity values. Zero query/key logits give the uniform softmax exactly. The centered affine input adds token biases \((3,2,1)/512\) to the scalar states. The three LayerNorm epsilons are \(1,(65/64)^2,(33/32)^2\), and all gains are one. The first block's denominator functions are already distinct and nonproportional on the input line \(z=(t,t,t)\), \(0\le t\le1\).

The exact layer test accepts all four vertices. Use each token's first coordinate as its class logit. After any positive number of these blocks the top token beats both competitors by more than \(1/4096\) on the whole ordered input set. The certified adjacent gap bound is approximately \(0.00048237\).

For the input line stated above, every marginal is increasing because all mixing weights are nonnegative. Its first-token minimum occurs at \(t=0\), while its second-token maximum occurs at \(t=1\). Combining them in the product abstraction gives a gap less than \(-0.291\). Both end values are real outputs at distinct inputs, while the pair violates the proven order. Changing only the top token's last epsilon to \(4\) yields an actual flip at \(t=1\), with a verified gap less than \(-0.149\).

### Exact boundary with two unequal radicals

On \(1\le x\le2\), normalize two copies of \(x(1,-1)\) with epsilons \(1\) and \(2\). Mix them by subtraction, subtract a centered bias \(c\), and apply three width-two LayerNorms with epsilon one. Before those last normalizations the scalar is

\[
h(x)-c,\qquad
h(x)=x/\sqrt{x^2+1}-x/\sqrt{x^2+2}.
\]

Its derivative is negative since \(((x^2+2)/(x^2+1))^3\le(3/2)^3<4\). The last three LayerNorms compose into \(y\mapsto y/\sqrt{1+3y^2}\), which is strictly increasing. The worst input is thus \(x=2\), and the sharp bias threshold for a strictly positive output is \(c_* = 2/\sqrt5-2/\sqrt6\). The certified gap is above \(1/100\) at \(c=1/16\) and strictly negative at \(x=2\), \(c=1/12\).

## Comparison with published work

- The prefix criterion in the unbiased stochastic-matrix special case is the classical stochastic order condition on row probabilities. The proof here extends that same prefix argument to affine maps with signed weights and token-specific scaling. LayerNorm on an invariant centered line then reduces to the same strictly increasing scalar map across all tokens. [Daley, Stochastically Monotone Markov Chains](https://doi.org/10.1007/BF00531852) · [Ba, Kiros, and Hinton, Layer Normalization](https://arxiv.org/abs/1607.06450)
- DeepT already preserves cross-token dependencies through multi-norm zonotopes, including a standard-LayerNorm experiment in §6.6. Its method and model scope are broader. This certificate targets one exact invariant and detects it with finitely many rational comparisons even at arbitrary depth in the stated class. [Bonaert et al., Fast and Precise Certification of Transformers](https://files.sri.inf.ethz.ch/website/papers/pldi21-transformers.pdf)
- Vertex-Softmax §3 certifies exact optima for a score-box abstraction. Ataei treats varying-query attention and conic relaxations. The dynamic case here uses the order of the score differences across rows. In the tied scalar model its weighted average is the same scalar attention kernel studied by Geshkovski et al. in the unnormalized continuous dynamics, equation (6.2). The order and gap argument above is for discrete steps with separate finite epsilons, offsets, and true LayerNorm. The repository's trained Tiny BERT certificate already combines more general attention and normalization through rigorously rounded Taylor expressions on a single edit domain. [Vertex-Softmax](https://arxiv.org/html/2605.10974v1#S3) · [Ataei, Conic Certification](https://arxiv.org/html/2611.00585v1) · [Geshkovski et al., The Emergence of Clusters in Self-Attention Dynamics](https://arxiv.org/abs/2305.05465) · [Pinned Tiny BERT certificate](https://github.com/easyvibecoding/math/tree/2aae797f844c8e862bb5ace7b43789b89df73e2f/research/tiny-bert-certificates)
- TorchLean already supplies formally specified rounding and LayerNorm error contracts for broader architectures. The arithmetic here concerns exact real evaluation with rational enclosures of radicals. Applying a rounding transfer to a specific Float32 graph is separate work. [TorchLean](https://arxiv.org/abs/2602.22631) · [LayerNorm error contracts](https://lean-dojo.github.io/TorchLean/docs/TorchLean/Verify/RuntimeApprox/TransformerBlock.html)

## Replay and formal coverage

Run from this directory with Python 3.10+:

~~~sh
python3 -B check.py --verify certificate.json
~~~

From the repository root with its pinned Lean toolchain and Mathlib:

~~~sh
lake env lean -DwarningAsError=true research/value-ranked-extensions-2026-12-03/layernorm/TokenOrder.lean
~~~

Python independently recomputes the reported rational bounds, proof premises and endpoint witnesses from the declared fixtures. Each square-root enclosure uses integer square root on the scaled rational, rounding the lower endpoint down and the upper endpoint up. The replay checks 1,296 signed comparison controls. The fixture domain coverage, derivative bound, and connection from the attention model to the covariance inequality are written proofs. Lean verifies the scalar LayerNorm identity, monotonicity of the nonnegative scalar state, the necessary-and-sufficient affine prefix criterion over arbitrary lists, and the finite weighted expectation comparison. These proofs use the standard Mathlib axioms only. The certificate establishes a structured real-arithmetic guarantee. General trained Transformers, unrestricted scores, and floating-point deployment remain outside the verified model.

Compile the standalone note with two passes of `pdflatex -halt-on-error note.tex`.
