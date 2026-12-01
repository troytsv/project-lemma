# Publication record

## Version 1.0.0 · 1 December 2026

**Manuscript.** Sparse Critical Restricted Sumsets in Prime Cyclic Groups, by Troy Valiyaparampil, independent researcher. The manuscript discloses OpenAI Codex’s contributions to screening, prior-work comparison, mathematical development, Lean verification and writing. [Manuscript](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Citation metadata](CITATION.cff)

**Scope.** Every finite progression-free integer set (B) of size (ellge5) has at least (3ell) distinct values of (2b-c) with (b,cin B). The corresponding prime-field bound holds for (p>6^{ell-1}). The bound excludes (|A+B|=p-1) when (|A|+2ellle p+1) and the restricted sumset has size (|A|+ell-2). The proof covers that endpoint in the stated sparse range. Independent human peer review and historical priority remain open.

**Verification.** [All three hosted jobs](https://github.com/troytsv/project-lemma/actions/runs/46586909306) passed at the exact tagged commit. An anonymous audit matched the downloaded assets and checksum manifest to the tag and compared each source ZIP entry with the tagged Git tree. The conventional argument uses ordered translates, parity and a pigeonhole proof of rectification. The independent theorem specifications cover the integer expansion, its prime-field version and the endpoint exclusion. The exact-arithmetic examples are supplementary checks covering 3,824 integer sets, 24 modular-to-integer lifts and an arithmetic-progression control. [Replay instructions](formal/VERIFICATION.md) · [Lean contracts](formal/theorem-contracts.json)

**Reproducibility.** The [tagged source](https://github.com/troytsv/project-lemma/tree/sparse-critical-sumsets-v1.0.0/problems/004-sparse-critical-sumsets) and [release assets](https://github.com/troytsv/project-lemma/releases/tag/sparse-critical-sumsets-v1.0.0) identify the versioned package.
