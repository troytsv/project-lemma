# Gap-Vertex Labellings of Generalized Petersen Graphs with Odd Inner Step

Assign each vertex a label. At each vertex take the largest minus the smallest label among its neighbors. The vertex-gap number is the least h for which labels from 0 to h−1 give adjacent vertices different gaps.

For 0 < 2k < n, the generalized Petersen graph P(n,k) has 2n vertices, n in each layer. For odd k ≥ 3 and odd n ≥ 9k its vertex-gap number is three. For k = 3, 5 and 7 the same holds for **every** odd n > 2k. Sundarrajan and Murugan previously settled the case of even n and odd k, along with several overlapping families. The [full classification in Problem 016](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.1) covers all admissible pairs (n,k). [Original paper](https://doi.org/10.61091/ars168-08) · [Priority review](solution/PRIORITY.md)

[Version 1.0.6 release](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-labellings-v1.0.6) (28 December 2026) · [Manuscript](paper/paper.pdf) · [Lean theorems](formal/Problem008.lean) · [Graph and gap definitions](formal/Physical.lean) · [Reproduction instructions](formal/VERIFICATION.md) · [Publication record](PUBLICATION.md)
