# Release review · 12 December 2026

Candidate paper.pdf SHA-256
`2f1d2b528278f40b467ca0c84aa06c282b1bb39063d2e1a021a73d545b329f72`

- The draft reader checked the star and triangle counts, the small q cases, the balanced product over nonempty groups and the pairing of unequal bins. Both star constructions were independently enumerated through q=6. The ordinary threshold was checked against [the 1996 paper, pp. 252–254](https://ajc.maths.uq.edu.au/pdf/13/ocr-ajc-v13-p247.pdf#page=6) and the comparison against [Corollary 3.3 in v1](https://arxiv.org/pdf/2509.13913v1#page=8).
- A fresh PDF-only reader passed six internal checks. Pages 1–4 cover all 81 words, 75 once and six twice. Removing a row leaves at least three uncovered. The construction violates separation. Pages 4–6 distinguish the adaptable upper bound from the single-conflict asymptotic and handle empty remainders and unequal lengths. The reviewer separately checked all syndromes for six small parameter pairs.
- Companion files were checked outside the PDF review. The 19-row obstruction was verified by Lean and Python. The supplemental Lean declarations adaptable_threshold and choosable_threshold check the full three-list transition for all n. The general threshold and asymptotics are written proofs. Recompilation reproduced the PDF text and layout.

**Release decision — pass.** Separate agents read the draft and the final PDF. These checks support a preprint. Journal peer review and exclusive priority are not implied.
