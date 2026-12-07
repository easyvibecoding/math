# Local verification record

Final PDF SHA-256: 2c7241cf86f0a9611c0f8d9e7e091406a540f2fed1a066736cba95e19cb16c01.

A PDF-only independent reader checked the two-line gluing, tree recurrence,
degree bounds, three-line obstruction and strict linear extension. The
reader also checked the revised parity theorem, insertion at the wrap,
minimality, probe signs and final hypergraph corollary. No blocking issue
remained. The check of the last PDF focused on the hypergraph corollary.
The two earlier PDFs were fixed by SHA-256
d6a803e0d3c944fba9f21441e2265e13c0d758e44d4750c2b9d977c301f0df68
(early two-line draft) and
2393796873a8dce554fce69ac16d212df2a2801d6dfe7410728fac23cecf6ad5
(parity and minimality draft). The final read-back matches the hash above.

Independent exact checks reconstructed the printed deletion witnesses to
17 lines, checked the contact replacement on every cut for lengths 5
through 101, and checked generic even pencil layouts for even lengths 6
through 50. The reader also reconstructed all six nonforbidden pair
states for the two deletion types at five lines and carried them through
11 lines. The PDF-only review did not re-run the repository code or Lean,
and did not inspect the earlier cited reduction. The corollary uses its
nonexistence implication. The deletion witnesses are also checked directly
as literal point-on-segment incidences by the local replay. In the final
independent check, all three point-deletion types passed through 11
lines and an intentionally stale far-contact coordinate was rejected.

Repository replay matched the committed results twice with Python 3.12.8,
including a separate hash seed. Lean 4.19.0 under warning-as-error passed,
and ProofAudit checked the 26 declarations in TwoSeparator. The existing
claim-index command passed without changing its scope. The PDF was
compiled twice by the repository single-paper command and read back with
pdftotext. This is local verification, not a publication or priority
claim.
