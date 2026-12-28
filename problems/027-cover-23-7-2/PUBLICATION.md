# Verification record for Problem 027

## Version 1.0.1 · 28 December 2026

[Paper](paper/paper.pdf) · [Citation](CITATION.cff) · [Eight statements](Statement.lean) · [Reproduction guide](checks/README.md)

References to Tables 1–4 and Figure 1 now lead to the top of the displayed data. The decoding notes remain below them. The PDF checker expects the revised date, version and links. Gemini Neon reviewed the mathematics and presentation of [version 1.0.0](https://github.com/troytsv/project-lemma/releases/tag/cover-23-7-2-v1.0.0).

The results, constructions, data, proof and bibliography are unchanged. The proof revision is [c7afe66f](https://github.com/troytsv/project-lemma/commit/c7afe66f5b839cc629d69517b4913500a5d5a0ca). The statement guide below still applies.

## Version 1.0.0 · 21 December 2026

**Troy Valiyaparampil.** [Covering All Pairs of 23 Points with Seven-Element Sets](paper/paper.pdf). Project Lemma 027, preprint. [Citation](CITATION.cff) · [Reproduction guide](checks/README.md)

Theorem 1 excludes fifteen blocks even when a block may have fewer than seven points and the family may contain repetitions. For a cover on 23 points the minimum is 16. Corollary 2 gives the adjacent minimum on 22 points, the equal maxima for 13 through 15 blocks and the effect of a single larger block.

| Paper | [Formal statement](Statement.lean) and proof |
| --- | --- |
| Theorem 1, pp. 1–6 | [`impossible`, `atTwentyThree`, `full23`](formal/Answer.lean) |
| Corollary 2, pp. 1–2 | [`atTwentyTwo`, `full22`, `limit`, `plateau`](formal/Answer.lean) |
| Table 1 merger, p. 2 | [`oneExtra`](formal/Literal.lean) |

All declarations are in the namespace `SmallSeven`. The formal proof covers the original indexed sets of points. It checks the relabellings and the integer inequalities used in the exclusion. The direct recursion in Section 4 and the separate enumeration in Section 6 provide computational cross-checks. The [verification workflow](../../.github/workflows/cover-23-7-2.yml) compares the source archive with the selected commit and rebuilds the formal proof from that archive.

See [earlier bounds and constructions](PRIORITY.md) for the upper bound of 16 and the previous lower bound of 15.

[Release](https://github.com/troytsv/project-lemma/releases/tag/cover-23-7-2-v1.0.0) · [Article](https://troytsv.github.io/project-lemma/papers/027/) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/cover-23-7-2-v1.0.0/cover-23-7-2-v1.0.0-sources.zip) · [Checksums](https://github.com/troytsv/project-lemma/releases/download/cover-23-7-2-v1.0.0/SHA256SUMS.txt)

### Checks for this edition

The [verification run](https://github.com/troytsv/project-lemma/actions/runs/50755419927/attempts/1) rebuilt the manuscript and proof at [`c7afe66f5b83`](https://github.com/troytsv/project-lemma/commit/c7afe66f5b839cc629d69517b4913500a5d5a0ca). The direct search excluded all 568 incidence patterns. A separate search in C started from a block containing as many points of degree four as possible and reached the same classes. The comparison of classes uses the first search’s permutation test. The [reproduction guide](checks/README.md) explains how to repeat both calculations.

The [Lean check](https://github.com/troytsv/project-lemma/actions/runs/50755419927/job/156622737861) rebuilt 46 modules from the source archive and audited 11,724 declarations. All [eight statements](https://github.com/troytsv/project-lemma/blob/cover-23-7-2-v1.0.0/problems/027-cover-23-7-2/Statement.lean) matched their specified propositions. Eight deliberate changes were rejected. The [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/50755419850/attempts/1) also passed. The only axioms used were `propext`, `Quot.sound` and `Classical.choice`.

The three downloads were checked against their SHA-256 digests. All 211 files in the source archive matched the [tagged source](https://github.com/troytsv/project-lemma/tree/cover-23-7-2-v1.0.0).

This preprint has not undergone independent human peer review. The contributions statement on page 7 describes the authorship and computational work.
