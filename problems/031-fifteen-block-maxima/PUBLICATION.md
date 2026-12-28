# Verification record for Problem 031

## Version 1.0.1 · 28 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-maxima-v1.0.1/fifteen-block-maxima-v1.0.1.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-maxima-v1.0.1/fifteen-block-maxima-v1.0.1-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-maxima-v1.0.0)

The links to Tables 1–5 and Figure 1 now open above the data and the drawing. On page 7, Lemma 5 makes explicit why a direction of positive weight accounts for at least one line through every row. Page 17 credits Gemini Neon’s review of version 1.0.0.

The results, constructions and [25 Lean statements](Statement.lean) are unchanged. The [reader check](paper/readback.py) uses the new date, version and tag. The [reproduction guide](checks/README.md#manuscript-and-data) gives the build settings for this edition.

[Lean sources at 4c19674e99ab](https://github.com/troytsv/project-lemma/tree/4c19674e99ab89f8ab1e552411d4d4b59566e154/problems/031-fifteen-block-maxima/formal) · [Earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/50849605988/job/156943891088)

## Version 1.0.0 · 21 December 2026

**Troy Valiyaparampil.** [The Maximum Order of a Pair Covering with Fifteen Blocks](paper/paper.pdf). Project Lemma 031, preprint. [Citation](CITATION.cff) · [Reproduction guide](checks/README.md) · [Prior work](PRIORITY.md)

Fifteen blocks of capacity 26 cover all pairs of 86 points. Covering 87 requires sixteen blocks. Capacity 26 is the only exception at or above two to the formula of [Paper 022](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.4). This paper establishes the first capacity from which that formula always holds and resolves the remaining small orders.

| Paper | [Exact statements](Statement.lean) and proof |
| --- | --- |
| Theorem 1, pp. 1–6 | [`from_thirteen` and `least_start`](formal/Spectrum78.lean) hold without any small-case assumptions. |
| Corollary 2, pp. 1–6 | [`complete`](formal/Spectrum78.lean) uses the two earlier exclusions [identified here](checks/README.md#the-two-earlier-exclusions). They cover capacities 3, 6, 7 and 12. The other capacities are included in `spectrum`. |
| Theorem 3, pp. 1–6 | [`minimum57` and `minimum87`](formal/Minimum78.lean) use distinct, exact-size blocks. [`shifted57` and `shifted87`](formal/TransferOne78.lean) prescribe each of fifteen sizes. |
| Theorem 4, pp. 2, 6–16 | [`shape`](formal/Shape78.lean) works on arbitrary real weights after zero entries are dropped. All weights on the given family must be nonnegative, and the positive types must intersect. |
| Theorem 6, p. 7 | [`exact_grid`](formal/ExactGrid78.lean) gives compatibility and [`nine_forced`](formal/Threshold78.lean) gives strict occurrence. The [equality example](formal/Endpoint78.lean) and [family below equality](formal/Below78.lean) show both thresholds are sharp. |
| Lemma 7, p. 8 | [`degree_bound`](formal/Price78.lean) and [`border_witness`](formal/Sharp78.lean) separate the strict degree bound from its endpoint. |

The statements are in the namespace `Stars15.Small`. The [verification workflow](../../.github/workflows/fifteen-block-maxima.yml) checks the examples, PDF and manuscript, compares the source archive with the commit, and builds the Lean proof from the archive. The proof derives the necessary inequalities from the original sets. The [independent elimination](checks/quints.py) reproduces the counts of Table 5. The counts are not premises of the proof.

[Release](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-maxima-v1.0.0) · [Article](https://troytsv.github.io/project-lemma/papers/031/) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-maxima-v1.0.0/fifteen-block-maxima-v1.0.0-sources.zip) · [Checksums](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-maxima-v1.0.0/SHA256SUMS.txt)

### Checks for this edition

The [verification run](https://github.com/troytsv/project-lemma/actions/runs/50849605988/attempts/1) rebuilt the manuscript and proof at [`4c19674e99ab`](https://github.com/troytsv/project-lemma/commit/4c19674e99ab89f8ab1e552411d4d4b59566e154). The [construction check](checks/designs.py) tested the actual blocks and 238,954 pairs across capacities 2–50. [Exact elimination](checks/quints.py) left no survivor among the 147 systems in Table 5. The proof uses direct inequalities for all seven multigraphs.

The [Lean check](https://github.com/troytsv/project-lemma/actions/runs/50849605988/job/156943891088) rebuilt 82 modules from the source archive and audited 1,328 declarations. All [25 statements](https://github.com/troytsv/project-lemma/blob/fifteen-block-maxima-v1.0.0/problems/031-fifteen-block-maxima/Statement.lean) matched their specified propositions. All 25 deliberate changes were rejected. The [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/50849606226/attempts/1) also passed. The only axioms used were `propext`, `Quot.sound` and `Classical.choice`.

The three downloads were checked against their SHA-256 digests. All 259 files in the source archive matched the [tagged source](https://github.com/troytsv/project-lemma/tree/fifteen-block-maxima-v1.0.0).

This preprint has not undergone independent human peer review. Page 17 identifies the data sources and contributions.
