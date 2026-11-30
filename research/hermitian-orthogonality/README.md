# Hermitian Orthogonality and Qutrit Measurements

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Hermitian proof in Lean 4](HermitianOrthogonality.lean) · [Measurement certificates in Lean 4](QutritContexts.lean)

- **Complex orthogonality.** Three-dimensional Hermitian ray embeddability is $\exists\mathbb C$-complete on connected bipartite graphs without four-cycles, for both edge-only and faithful embeddings. The 16-vertex Möbius–Kantor graph has a faithful complex embedding and no real embedding. [Exact example](field-examples.json)
- **Qutrit measurement menus.** A common Boolean assignment satisfies all 110 complete bases in the primitive integer cube of radius four. At radius five a known 49-ray Bub design gives a contradiction with 36 complete bases. We certify that 36 is optimal in the specific 86-basis menu made by completing every orthogonal pair in the radius-two cube. [Reproduction results](context-verification.json) · [Exact lower-bound certificate](minimum-contexts-certificate.json)
- **Quantum queries.** On a labelled chain of $N$ Fano gadgets, embedding is equivalent to the absence of any marked edge. For this promise the bounded-error classical and quantum adjacency-query bounds are $\Theta(N)$ and $\Theta(\sqrt N)$.

The complex transfer extends the earlier work on real embeddability and realization spaces. [Real embeddability](../orthogonal-embeddability/README.md) · [Realization spaces](../orthogonal-realization-spaces/README.md)

## Reproduce

Lean checks the faithful Hermitian transfer, equivalence with complex bilinear edge embeddings, the guarded nonincidence implication, and the normalized examples. It also checks the 36-basis witness, the colouring of the 110-basis catalogue, and the weighted hitting-set bound. The manuscript proves the complexity and query reductions. Python checks the full geometric enumeration and the 197-node minimum-basis certificate.

The checks were run on macOS arm64 with Python 3.15.2 and Lean 4.19.0. The search used SciPy 1.16.1 on Python 3.12.8 to find the rational certificate. The verification commands use Python 3.10 or later with its standard library. The same commands work on Ubuntu and WSL 2.

~~~sh
lake build
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/hermitian-orthogonality/verify_contexts.py |
    diff -u research/hermitian-orthogonality/context-verification.json -
python3 -B research/hermitian-orthogonality/verify_field_examples.py |
    diff -u research/hermitian-orthogonality/field-examples.json -
bash scripts/build-papers.sh /tmp/math-papers
~~~

The search command builds a finite integer menu, checks exact-one satisfiability, and removes redundant bases when it finds a contradiction. The witness command exports the certified 36 measurement settings as triples of primitive integer vectors.

~~~sh
python3 -B research/hermitian-orthogonality/verify_contexts.py --search 5
python3 -B research/hermitian-orthogonality/verify_contexts.py --witness
~~~

## Zenodo DOI

- Hermitian Orthogonality in Dimension Three and Certified Qutrit Measurement Menus · [10.5281/zenodo.24682352](https://doi.org/10.5281/zenodo.24682352)
