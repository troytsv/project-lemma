# Problem 024 · Publication record

## Version 1.0.4 · 28 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/six-row-zebra-paths-v1.0.4/six-row-zebra-paths-v1.0.4.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/six-row-zebra-paths-v1.0.4/six-row-zebra-paths-v1.0.4-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/six-row-zebra-paths-v1.0.3)

Theorem 1 now points to Table 1 on page 1. The caption sits directly above the maximum visit counts for widths 0 through 13. The results, path data and [previously verified Lean proofs](https://github.com/troytsv/project-lemma/actions/runs/49147131086/attempts/1) are unchanged.

## Version 1.0.3 · 19 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/six-row-zebra-paths-v1.0.3/six-row-zebra-paths-v1.0.3.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/six-row-zebra-paths-v1.0.3/six-row-zebra-paths-v1.0.3-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/six-row-zebra-paths-v1.0.2)

The paper labels the short-board counts and the cut data, ties the midpoint and insertion diagrams to the proofs and groups the jump words in tens. The conclusion distinguishes the constructed family from a count of all optimal paths. The results and Lean proofs are unchanged from v1.0.2.

## Version 1.0.2 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/six-row-zebra-paths-v1.0.2/six-row-zebra-paths-v1.0.2.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/six-row-zebra-paths-v1.0.2/six-row-zebra-paths-v1.0.2-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/six-row-zebra-paths-v1.0.1)

This edition standardizes theorem and proof typography, verification notes and references. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 7 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/b0020a5b3e365cf05c36d78ba23f7b1672213ff6/problems/024-six-row-zebra-paths/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49147131086/attempts/1).

## Previous publication record

## Version 1.0.1 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/six-row-zebra-paths-v1.0.1/six-row-zebra-paths-v1.0.1.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/six-row-zebra-paths-v1.0.1/six-row-zebra-paths-v1.0.1-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/six-row-zebra-paths-v1.0.0)

This edition shortens the closing credit and links the paper to its release. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 7 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/b0020a5b3e365cf05c36d78ba23f7b1672213ff6/problems/024-six-row-zebra-paths/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49147131086/attempts/1).

## Previous publication record

13 December 2026. Version 1.0.0. [Paper](paper/paper.pdf) · [Reproduction instructions](formal/VERIFICATION.md) · [Citation](CITATION.cff)

[Release](https://github.com/troytsv/project-lemma/releases/tag/six-row-zebra-paths-v1.0.0) · [Article](https://troytsv.github.io/project-lemma/papers/024/) · [Interactive paths](https://troytsv.github.io/project-lemma/papers/024/walkthrough.html) · [Tagged source](https://github.com/troytsv/project-lemma/tree/b0020a5b3e365cf05c36d78ba23f7b1672213ff6/problems/024-six-row-zebra-paths) · [Verification](https://github.com/troytsv/project-lemma/actions/runs/49147131086/attempts/1)

The clean Linux build checked all seven statements. The public archive matched the 178 files selected from the release commit. [SHA-256 checksums](https://github.com/troytsv/project-lemma/releases/download/six-row-zebra-paths-v1.0.0/SHA256SUMS.txt) cover the paper and source archive.

| Claim | Evidence |
| --- | --- |
| Exact six-row maximum, both orientations, all widths, sharp threshold | Theorem 1, [formal contracts](Statement.lean), [path data](paths/README.md) |
| Forced pair of visits and row classes | Theorem 2, Figure 1, [proof](formal/Central.lean) |
| At least 136 choices per twelve new columns | Theorem 3, [literal injective family](formal/Count.lean), [reconstruction](paths/patterns.py) |
| Lean review | The 34 inherited modules were compiled from source with nine pinned dependencies. Five new modules were then compiled against them. Combined checks matched 39 modules, 1,223 local kernel declarations and seven specified theorem types. All 29 altered propositions failed as expected. [Procedure](formal/VERIFICATION.md) |
| Reader checks | Two PDF readers recovered 2,822 visits across 31 paths, both numbered grids, nine strip routes and two route substitutions. A separate check compares the seven drawn jumps with route a. [Reproduction](paper/readback.py) |
| Attribution | [Prior work](PRIORITY.md) and AI contributions on page 8. Independent human peer review has not been established. |

The tests used Lean 4.36.0 with standard axioms only. Independent checks here refer to separate computations or AI readings. The MIT license covers original software, CC BY 4.0 the original manuscript and documentation.
