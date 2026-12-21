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

## Prior work

The [1995 table and key](https://arxiv.org/pdf/math/9502238v1#page=6) credit a Todorov construction for the upper bound of 16. Table 1 reproduces block lists from [Daniel Gordon's archived collection](https://doi.org/10.5281/zenodo.24119701). On 21 December 2026, the [Covering Repository](https://www.coveringrepository.com/systems.aspx?k=7&m=2&t=2) listed bounds 15 and 16 for 23 points. The advance claimed here is the lower bound of 16. The [fifteen-block formula](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.4) covers capacities at least 27. This calculation at seven is separate.

This preprint has not undergone independent human peer review. The contributions statement on page 7 describes the authorship and computational work.
