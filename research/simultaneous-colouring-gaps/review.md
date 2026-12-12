# Release review · 12 December 2026

Candidate paper.pdf SHA-256
`1c803b90720b8182a2adccd23c0e0eedba8004902b0203f2aeb9783d5cb07218`

- The draft reader checked both directions of the residual-list criterion, including an empty forbidden set and arbitrary root edges, the singleton base and zero gaps. They tested 22,186 small capacity configurations and checked [Problems 2.7 and 2.11](https://arxiv.org/pdf/2509.13913v1#page=5) and the [random-pair argument](https://doi.org/10.1002/jgt.22646). The abstract now quantifies k first.
- A fresh PDF-only reader passed six internal checks. Page 2 supplies Hall capacity and a sharp star obstruction. Pages 2–3 handle the case X(H)=1 separately. Page 3 gives strict inequalities even at k=0. Pages 3–4 cover both zero offsets and the connectivity cut. The reviewer also tested 720 triangle and 150 four-cycle assignments at t=2 and recovered six failing assignments among 270 on the star.
- External checks were handled separately. Lean 4.19.0 checks Theorem 1 through SimultaneousGaps.unbounded and the residual equivalence through sep_lift_iff. Theorem 4 remains a written proof. A clean rebuild reproduced the PDF text and layout.

**Release decision — pass.** Separate agents read the draft and the final PDF. These checks support a preprint. Journal peer review and exclusive priority are not implied.
