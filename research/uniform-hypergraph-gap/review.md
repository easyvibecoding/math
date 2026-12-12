# Release review · 12 December 2026

Candidate paper.pdf SHA-256
`f5e5de6d12e11d526a21aae99b3170d10a1b25a6b93f7265066e4641dfd791ae`

- A draft reader checked [Problem 2.10 and Proposition 2.5](https://arxiv.org/pdf/2601.06990v1#page=5), the two list conventions, the complete-hypergraph estimates and twelve small affine examples. The reference to the existing recursive construction was corrected to Proposition 2.6. For uniformities at least three the unbounded pairwise gap follows already from the cited older bounds.
- A fresh PDF-only reader passed seven internal checks. Pages 1–2 separate the quantifiers and both Hall arguments. Pages 3–4 retain pairwise separation at the connector and force an obstruction in one copy. Pages 4–5 handle the single-root case, chromatic number three, uniformity one and the complete examples. Page 6 identifies the boundary of formal verification. The reader tested 607 small multisets of lists and the minimal t=k=1 construction for uniformities two through five.
- Lean checks the root, avoidance and conditional copy arguments. The recursive base, attachment and connectivity have written proofs. Recompilation reproduced the text and layout. The companion graph paper is in the same release commit under [simultaneous-colouring-gaps](../simultaneous-colouring-gaps/paper.pdf).

**Release decision — pass.** Separate agents read the draft and the final PDF. These checks support a preprint. Journal peer review and exclusive priority are not implied.
