# Publication record

## Version 1.0.1 · 11 December 2026

**Editorial revision.** The nine-row construction now includes a worked check of all three edge types at one index of the graph P(27,3). The scope section links the later [complete classification](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.1). Both odd-step theorems and their Lean contracts retain the stated ranges. [Manuscript](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Citation metadata](CITATION.cff)

## Version 1.0.0 · 1 December 2026

**Manuscript.** Gap-Vertex Labellings of Generalized Petersen Graphs with Odd Inner Step, by Troy Valiyaparampil, independent researcher. The manuscript credits prior generalized Petersen graph labelling results. [Manuscript](https://github.com/troytsv/project-lemma/releases/download/petersen-gap-labellings-v1.0.0/petersen-gap-labellings-v1.0.0.pdf) · [LaTeX source](https://github.com/troytsv/project-lemma/tree/petersen-gap-labellings-v1.0.0/problems/008-petersen-gap-labellings/paper/paper.tex) · [Citation metadata](https://github.com/troytsv/project-lemma/tree/petersen-gap-labellings-v1.0.0/problems/008-petersen-gap-labellings/CITATION.cff)

**Scope.** The vertex-gap number of P(n,k) is three for odd k ≥ 3 and odd n ≥ 9k. For k in {3,5,7}, it is three at every admissible odd n > 2k. These results address a portion of Sundarrajan and Murugan's conjecture. Historical priority remains open. [Priority review](solution/PRIORITY.md)

**Verification.** [All three hosted jobs](https://github.com/troytsv/project-lemma/actions/runs/46598537463) passed at the exact tagged commit. An anonymous audit matched the downloaded assets and checksum manifest to the tag and compared each ZIP entry with the tagged Git tree. Six Lean modules connect the finite word and strip constructions to the gap number on the actual graph. Both exact theorem contracts are audited. The supplementary adjacency checker verifies 39 explicit words, 137 further strip or splice instances, and two negative controls. [Replay instructions](formal/VERIFICATION.md) · [Contracts](formal/theorem-contracts.json)

**Reproducibility.** The [tagged source](https://github.com/troytsv/project-lemma/tree/petersen-gap-labellings-v1.0.0/problems/008-petersen-gap-labellings) and [release assets](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-labellings-v1.0.0) identify the versioned package.
