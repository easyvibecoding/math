# An Unbounded Gap between Separation and Adaptable Choosability in Uniform Hypergraphs

English · [繁體中文](README.zh-TW.md) · [Preprint](paper.pdf) · [LaTeX](paper.tex) · [Lean](HyperGap.lean) · [Review](review.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119679)

Chia Chuan Hsu · 12 December 2026 · Version 1

**Theorem 1 prescribes an exact gap on a connected hypergraph with chromatic number three.** Fix the edge size $r\ge2$ and a gap $k\ge1$. For every sufficiently large integer $s$, the construction has separation choice number $s$ and adaptable and ordinary choice numbers $s+k$. There are no repeated edges. The construction does not require linearity.

The separation result holds under two conventions. Pairwise separation allows at most one shared colour between any two lists in a common edge. Edgewise separation bounds only the intersection of all lists in each edge. The former is used in [Casselgren and Eriksson, Proposition 2.5](https://arxiv.org/pdf/2601.06990v1#page=5). Their [Problem 2.10](https://arxiv.org/pdf/2601.06990v1#page=7) also includes $r=1$ literally. A singleton edge makes a proper colouring impossible, so the pairwise separation choice number is then not finite. Section 5 treats this boundary separately.

## Construction and earlier results

Write $t=s-1$. Lemma 4 constructs $B_{r,k}$, and the theorem applies for every $t\ge\max\{k,\Delta(B_{r,k})\}$. The [companion graph paper](../simultaneous-colouring-gaps/README.md) uses individual roots. Here each root group can force a colour to occur at least $r-1$ times, excluding that colour at every vertex of one copy. For separated lists, two matching arguments control these losses. An additional connected piece enforces the pairwise lower bound for $r\ge3$.

For fixed $r\ge3$, unboundedness under pairwise separation alone already follows from the estimates of [Kostochka and Zhu, Proposition 2.3](https://kostochk.web.illinois.edu/docs/2008/sidma08z.pdf#page=3) and [Kratochvíl, Tuza and Voigt as recorded by Füredi, Kostochka and Kumbhat, Theorem 1](https://arxiv.org/pdf/1109.2969v1#page=2). Section 5 gives an unbounded ratio even under edgewise separation on complete hypergraphs, including the exact edgewise value $p+1$ when $n=(r-1)p(p+1)$ for a prime power $p$.

## Verification

[HyperGap.lean](HyperGap.lean) formalizes the following results in namespace `HyperGap`.

* `root_group` and `avoid_of_degree` prove Lemmas 2 and 3.
* `separated_upper`, `ordinary_upper` and `adaptable_lower` prove the three bounds on the construction $G_0$ under the respective hypotheses on the base, the lists and the sizes of the root groups. Section 6 gives the exact assumptions.

The recursive construction of the base, the connection enforcing pairwise separation, the chromatic number and the comparison with complete hypergraphs have written proofs. The manuscript uses no numerical experiments. OpenAI Codex (GPT-6) assisted with the proofs, literature checks, formalization, drafting and review.

From the repository root, use the pinned Lean 4.19.0 toolchain and XeLaTeX on Ubuntu 24.04 or macOS. Windows users can follow the Ubuntu steps under WSL 2.

```
lake build HyperGap
bash scripts/build-papers.sh /tmp/hypergap-papers research/uniform-hypergraph-gap/paper.tex
```

Local checks ran on an Apple M2 with macOS 27.2.1.
