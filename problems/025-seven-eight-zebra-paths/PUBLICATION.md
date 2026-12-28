# Verification record for Problem 025

## Version 1.0.4 · 28 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/seven-eight-zebra-paths-v1.0.4/seven-eight-zebra-paths-v1.0.4.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/seven-eight-zebra-paths-v1.0.4/seven-eight-zebra-paths-v1.0.4-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/seven-eight-zebra-paths-v1.0.3)

The first two table links now open above their data. The seven-row argument treats width zero separately. The paper credits the 8 × 15 result in Paper 024’s proof files and distinguishes the upper bound and construction at width 21. The PDF checker uses the new date, version and release link. All 32 starting paths, 12 cuts, theorem statements in Lean and proof sources are unchanged.

## Version 1.0.3 · 19 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/seven-eight-zebra-paths-v1.0.3/seven-eight-zebra-paths-v1.0.3.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/seven-eight-zebra-paths-v1.0.3/seven-eight-zebra-paths-v1.0.3-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/seven-eight-zebra-paths-v1.0.2)

The paper connects the width tables and deletion diagrams to the six-column construction. The printed jump words are grouped in tens, with directions for reconstructing the paths and switching one visit. The results and Lean proofs are unchanged from v1.0.2.

## Version 1.0.2 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/seven-eight-zebra-paths-v1.0.2/seven-eight-zebra-paths-v1.0.2.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/seven-eight-zebra-paths-v1.0.2/seven-eight-zebra-paths-v1.0.2-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/seven-eight-zebra-paths-v1.0.1)

This edition standardizes theorem and proof typography, verification notes and references. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 10 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/7fc4390187d796ce3cad8dcf42add2258da609d5/problems/025-seven-eight-zebra-paths/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49168597082/attempts/1).

## Previous publication record

## Version 1.0.1 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/seven-eight-zebra-paths-v1.0.1/seven-eight-zebra-paths-v1.0.1.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/seven-eight-zebra-paths-v1.0.1/seven-eight-zebra-paths-v1.0.1-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/seven-eight-zebra-paths-v1.0.0)

This edition shortens the closing credit and links the paper to its release. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 10 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/7fc4390187d796ce3cad8dcf42add2258da609d5/problems/025-seven-eight-zebra-paths/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49168597082/attempts/1).

## Previous publication record

**Version 1.0.0, 13 December 2026.** [Paper](paper/paper.pdf) · [Sources and scope](PRIORITY.md) · [Exact statements and replay](formal/VERIFICATION.md)

The claim is the exact maximum length on every rectangle with one side seven or eight, together with an exponential lower bound on the number of distinct optimal visited sets with common ordered endpoints on seven rows. The open path may cross itself and may start and end anywhere.

| Check | Local result |
| --- | --- |
| Conventional review | An independent same-family AI reviewer checked the upper bounds, all 32 starting paths and the repeated insertions. A separate AI reader checked the PDF. The equality case on 8 × 5 omits five isolated squares, since 16 components remain after 10 deletions. |
| Finite evidence | The two physical checkers verify the short boards, all crossing sets and the repeated construction. The direct constructor agrees with successive insertions. A separate PDF-only calculation reconstructs the 1,702 jumps, tests altered data and then compares to the coordinate tables. |
| Lean | All 55 modules compiled locally from source in stages with pinned library caches. Source and object identities were checked between stages. The audit covered 1,761 kernel declarations and ten exact types. All 38 changed types produced the specified rejection. |
| Scope | The exact square counts in earlier sources are credited in the paper. Earlier historical coverage is incomplete. AI review and formal verification are recorded separately from human review. |

[Release](https://github.com/troytsv/project-lemma/releases/tag/seven-eight-zebra-paths-v1.0.0) · [Article](https://troytsv.github.io/project-lemma/papers/025/) · [Interactive example](https://troytsv.github.io/project-lemma/papers/025/choices.html) · [Tagged source](https://github.com/troytsv/project-lemma/tree/7fc4390187d796ce3cad8dcf42add2258da609d5/problems/025-seven-eight-zebra-paths) · [Verification](https://github.com/troytsv/project-lemma/actions/runs/49168597082/attempts/1)

The clean Linux build checked all 55 modules and all ten statements. The public source archive matched the 198 files selected from the release commit. [SHA-256 checksums](https://github.com/troytsv/project-lemma/releases/download/seven-eight-zebra-paths-v1.0.0/SHA256SUMS.txt) cover the paper and source archive.
