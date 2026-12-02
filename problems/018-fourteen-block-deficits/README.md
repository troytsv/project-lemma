# Problem 018 · An Exact Eventual Formula for Pair Coverings with Fourteen Blocks

Let $N_{14}(k)$ be the largest number of points whose pairs can all be covered by at most fourteen blocks, each containing at most $k$ points. For every integer $k\ge112$, the maximum is $\lfloor23k/7\rfloor-1$ in the nine residue classes **1, 2, 6, 7, 11, 14, 15, 18, 19 modulo 21**, and $\lfloor23k/7\rfloor$ in the remaining twelve classes. Coverings of the stated orders exist for every $k\ge6$. The least threshold lies between 6 and 112, inclusive.

The fractional value comes from Problem 001. Problem 017 classified every attaining real weighting. Compactness now forces a Barker copy into all sufficiently large near-optimal supports. Counting the intersections with nine Barker four-edges modulo three gives the nine one-point losses. Version 3 gives an explicit stability estimate for every covering whose order satisfies $357v\ge1171k$. At that density a Barker copy already occurs in its incidence support. [Fractional value](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.0) · [Barker uniqueness](https://github.com/troytsv/project-lemma/releases/tag/mills-14-extremizers-v1.0.0)

To find the least threshold, test whether fourteen blocks of capacity $t$ cover all pairs of $\lfloor23t/7\rfloor$ points. The 14 capacities lie in four progressions of step 21, endpoints included.

| First capacity | Last capacity | Count |
| ---: | ---: | ---: |
| 23 | 86 | 4 |
| 27 | 111 | 5 |
| 15 | 36 | 2 |
| 19 | 61 | 3 |

If none of the 14 covers exists, the least threshold is 6. Otherwise it is one more than the largest successful test capacity. The values $C(16,5,2)=15$ and $C(19,6,2)=15$ used at the two small capacities come from the literature. Feasibility of the 14 cases remains open in this investigation. [Greig, Li and van Rees, Theorem 8.1](https://citeseerx.ist.psu.edu/document?doi=539c8208e8dd780a564e2d51f800037bbce9bbbe&repid=rep1&type=pdf#page=46)

Lean verifies the maximum and the finite reduction on labelled points and blocks. Two separate programs check the residue inequality, the structural estimates, the finite list and explicit coverings. These checks share the published incidence and construction data. Independent human peer review is pending.

[Plain-English guide with worked examples](GUIDE.md) · [Manuscript](paper/paper.pdf) · [Physical cutoff](formal/Mills018/Threshold/Sharper.lean) · [Finite reduction and full list](formal/Mills018/Threshold/Sharper.lean) · [Theorem contracts](formal/theorem-contracts.json) · [Verification](formal/VERIFICATION.md) · [Residue checker](checks/verify.py) · [Threshold and replication checker](checks/sharper.py) · [Seed data](checks/seeds.json) · [Priority and comparisons](solution/PRIORITY.md) · [Publication record](PUBLICATION.md) · [Citation](CITATION.cff)
