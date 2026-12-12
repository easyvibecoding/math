# Release review · 12 December 2026

Candidate paper.pdf SHA-256
`6c73d1d738608e5b662c375ad2ac245ef2bc47a659b15d7b7a4feea487d2d701`

- The draft reader checked [Theorem 4.3 and Problem 4.4](https://arxiv.org/pdf/2509.13913v1#page=10), missing restrictions and arbitrary deletion. The proof makes the treatment of inactive restrictions explicit.
- A fresh PDF-only reader passed seven internal checks. They reconstructed the planar drawing on page 2, the three blocked root values and the 18 vertices and 38 edges. On pages 3–4 they enumerated all 300,125 reduced specifications and found exactly 48 failures with the two xz positions ordered. None had a missing position. Each edge also has at least three assignments violating only that edge within its copy at the blocked root.
- Separate checks matched the edge data and the Python replay. Lean checks the six bounds on the intact graph. The drawing and universal deletion argument are written proofs. The abstract and page 5 distinguish these checks from a minimum-order claim. Recompilation reproduced the PDF text and layout.

**Release decision — pass.** Separate agents read the draft and the final PDF. These checks support a preprint. Journal peer review and exclusive priority are not implied.
