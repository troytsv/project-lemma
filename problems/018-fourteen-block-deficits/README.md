# Problem 018 · An Exact Eventual Formula for Pair Coverings with Fourteen Blocks

Let $N_{14}(k)$ be the largest number of points whose pairs can all be covered by at most fourteen blocks, each containing at most $k$ points. For every sufficiently large integer $k$, the maximum is $\lfloor23k/7\rfloor-1$ in the nine residue classes **1, 2, 6, 7, 11, 14, 15, 18, 19 modulo 21**, and $\lfloor23k/7\rfloor$ in the remaining twelve classes. Coverings of the stated orders exist for every $k\ge21$. The threshold beyond which the matching upper bound holds is existential.

The fractional value comes from Problem 001. Problem 017 classified every attaining real weighting. Compactness now forces a Barker copy into all sufficiently large near-optimal supports. Counting the intersections with nine Barker four-edges modulo three gives the nine one-point losses. Seventeen pairwise-intersecting incidence patterns suffice for every construction. [Fractional value](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.0) · [Barker uniqueness](https://github.com/troytsv/project-lemma/releases/tag/mills-14-extremizers-v1.0.0)

Lean verifies the maximum on actual labelled points and blocks. A separate program checks all 9,002 compatible masks and 63 explicit coverings. The manuscript and verification use the same published Barker labelling and seed data. Independent human peer review is pending.

[Manuscript](paper/paper.pdf) · [Lean theorem](formal/Mills018/Main.lean) · [Theorem contracts](formal/theorem-contracts.json) · [Verification](formal/VERIFICATION.md) · [Independent checker](checks/verify.py) · [Seed data](checks/seeds.json) · [Priority and comparisons](solution/PRIORITY.md) · [Publication record](PUBLICATION.md) · [Citation](CITATION.cff)
