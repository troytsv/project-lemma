# Publication record

## Version 1.0.0 · 1 December 2026

**Manuscript.** A Uniform Cubic Lower Bound for Latin Rectangle Imbalance, by Troy Valiyaparampil, independent researcher. The manuscript credits Li and Ganesh for the prior asymptotic bounds and TrureTuring for the cut-energy method. It discloses OpenAI Codex's contributions. [Manuscript](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Citation metadata](CITATION.cff)

**Scope.** For k positive rows and n columns, the unordered-pair imbalance I satisfies 12I ≥ n³ − n − 2kn(n+1). For every fixed k ≥ 1 the limit inferior of the normalized minimum is at least 1/12. The exact two-row constant and sharpness of the common constant remain undetermined here. Independent human peer review is pending and historical priority of the quantitative bound remains undetermined. [Priority review](solution/PRIORITY.md)

**Verification.** [All three hosted jobs](https://github.com/troytsv/project-lemma/actions/runs/46602338184) passed at the exact tagged commit. An anonymous audit matched the downloaded assets and checksum manifest to the tag and compared each ZIP entry with the tagged Git tree. Four Lean modules prove the finite inequality and its fixed-row asymptotic consequence. The independent checker reconstructs symbol positions from ordinary rows and checks the finite inequality with integer arithmetic. [Replay instructions](formal/VERIFICATION.md) · [Contracts](formal/theorem-contracts.json)

**Reproducibility.** The [tagged source](https://github.com/troytsv/project-lemma/tree/latin-rectangle-imbalance-v1.0.0/problems/010-latin-rectangle-imbalance) and [release assets](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-imbalance-v1.0.0) identify the versioned package.
