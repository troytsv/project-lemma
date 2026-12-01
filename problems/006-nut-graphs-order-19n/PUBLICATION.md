# Publication record

## Version 1.0.0 · 1 December 2026

**Manuscript.** Nut Graphs of Order 19n with Two Vertex Orbits and Three Edge Orbits, by Troy Valiyaparampil, independent researcher. The manuscript credits Rozman and Šparl's general construction and discloses the contributions of OpenAI Codex. [Manuscript](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Citation metadata](CITATION.cff)

**Scope.** For every odd integer n ≥ 3, a cycle of triangle and 4-by-4 rook fibers yields a simple nut graph of order 19n with two vertex orbits and three undirected edge orbits under its full automorphism group. The family covers exactly fifteen orders from the 66 in Table 5 of Rozman and Šparl. The construction leaves 2,839 and the broader conjecture outside the stated result. Independent human peer review and historical priority of this specialization remain open. [Primary Table 5](https://arxiv.org/html/2508.17842#S5.T5) · [Priority review](solution/PRIORITY.md)

**Verification.** [All three hosted jobs](https://github.com/troytsv/project-lemma/actions/runs/46594644584) passed at the exact tagged commit. An anonymous audit matched the downloaded assets and checksum manifest to the tag and compared each source ZIP entry with the tagged Git tree. Six local Lean modules implement the construction, full-automorphism orbit counts, odd-cycle recurrences and adjacency-kernel characterization. Five contracts check the stated results. Independent finite controls build the graph and check its rank and symmetry at five small orders. Those controls are supplementary to the universal proof. [Replay instructions](formal/VERIFICATION.md) · [Contracts](formal/theorem-contracts.json)

**Reproducibility.** The [tagged source](https://github.com/troytsv/project-lemma/tree/nut-graphs-order-19n-v1.0.0/problems/006-nut-graphs-order-19n) and [release assets](https://github.com/troytsv/project-lemma/releases/tag/nut-graphs-order-19n-v1.0.0) identify the versioned package.
