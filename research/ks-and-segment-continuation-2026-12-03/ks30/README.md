# Eleven complete bases are necessary for real three-dimensional Kochen–Specker sets

English · [繁體中文](README.zh-TW.md) · [Paper](eleven-bases.pdf) · [TeX](eleven-bases.tex) · [Zenodo v2](https://doi.org/10.5281/zenodo.24783258)

**Any collection of at most ten real three-dimensional complete orthogonal bases admits a pairwise nonorthogonal set meeting every basis exactly once.** A selected shared ray counts in each basis that contains it. This proves the eleven-basis lower bound directly for every pattern of overlaps. [Paper, revision 2](eleven-bases.pdf) · [Coverage and replay](ELEVEN-REPLAY.md)

A random direction orders all rays by squared projection, with one common tie rule. In each basis the largest ray above \(93/200\) becomes a tentative choice. An ascending greedy pass resolves conflicts between intersecting bases. When an earlier kept ray cancels a later one, the earlier ray itself covers the basis of the discarded ray. A fourth-moment bound counts all thirty ray–basis incidences, including repeats of shared rays. Two exact-arithmetic replays bound the probability of a missed basis or a conflict between disjoint bases by **0.99979999** and **0.99776869**. The same inequality covers every subset of the 45 basis pairs eligible for conflict checks.

Lean 4 verifies uniqueness of the common perpendicular for real rays, the ascending greedy algorithm, the exact-one coverage guarantee, and the energy and scalar inequalities. The manuscript supplies the spherical probability argument. [Greedy proof](ElevenReduction.lean) · [Energy and arithmetic](FrameEnergy.lean) · [Primary result](evidence/analytic-global.json) · [Independent result](evidence/independent-global.json)

For ten bases covering 29 rays, the independent uniform bound sharpens to **0.99582680**.
