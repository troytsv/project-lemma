# Verification record for Problem 027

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

This preprint has not undergone independent human peer review. The contributions statement on page 7 describes the authorship and computational work.
