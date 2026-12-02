# Problem 018 · An Exact Eventual Formula for Pair Coverings with Fourteen Blocks

Let $N_{14}(k)$ be the largest number of points whose pairs can all be covered by at most fourteen blocks, each containing at most $k$ points. For every integer $k\ge91$, the maximum is $\lfloor23k/7\rfloor-1$ in the nine residue classes **1, 2, 6, 7, 11, 14, 15, 18, 19 modulo 21**, and $\lfloor23k/7\rfloor$ in the remaining twelve classes. Coverings of the stated orders exist for every $k\ge6$. The least threshold lies between 6 and 91, inclusive.

Here the capacity is the largest allowed size of a block. The fractional value comes from Problem 001. Problem 017 classified every attaining real weighting. The original compactness argument forces a Barker copy into all sufficiently large near-optimal supports. Counting the intersections with nine Barker four-edges modulo three gives the nine one-point losses. Version 4 uses the density $364/111$. In the range needed for the new bound, the proof forces a Barker copy using the incidence cases with ten, eleven or twelve four-element patterns. [Fractional value](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.0) · [Barker uniqueness](https://github.com/troytsv/project-lemma/releases/tag/mills-14-extremizers-v1.0.0)

At capacity 111, the maximum is $N_{14}(111)=363$ even though the undiminished fractional floor is 364. Exactly 15 blocks of capacity 111 are needed to cover all pairs on 364 points. For the upper construction, restrict the published 15-block ratio-$3/10$ covering from 370 to 364 points. [Ratio family, Problem 002 v2](https://github.com/troytsv/project-lemma/releases/tag/cover-40-12-2-v2.0.0)

To find the least threshold, test whether fourteen blocks of capacity $t$ cover all pairs of $\lfloor23t/7\rfloor$ points. The 13 capacities lie in four progressions of step 21, endpoints included.

| First capacity | Last capacity | Count |
| ---: | ---: | ---: |
| 23 | 86 | 4 |
| 27 | 90 | 4 |
| 15 | 36 | 2 |
| 19 | 61 | 3 |

If none of the 13 covers exists, the least threshold is 6. Otherwise it is one more than the largest successful test capacity. The values $C(16,5,2)=15$ and $C(19,6,2)=15$ used at the two small capacities come from the literature. Feasibility of the 13 cases remains open in this investigation. [Greig, Li and van Rees, Theorem 8.1](https://citeseerx.ist.psu.edu/document?doi=539c8208e8dd780a564e2d51f800037bbce9bbbe&repid=rep1&type=pdf#page=46)

Lean verifies the exact covering number, the cutoff and the finite reduction on labelled points and blocks. The conventional replays check the residue inequality, the structural estimates, the finite lists and explicit coverings. These checks share the published incidence and construction data.

[Plain-English guide with worked examples](GUIDE.md) · [Manuscript](paper/paper.pdf) · [Exact covering checker](checks/capacity111.py) · [Prior cutoff and finite reduction](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v3.0.0) · [Theorem contracts](formal/theorem-contracts.json) · [Verification](formal/VERIFICATION.md) · [Residue checker](checks/verify.py) · [Threshold and replication checker](checks/sharper.py) · [Seed data](checks/seeds.json) · [Priority and comparisons](solution/PRIORITY.md) · [Publication record](PUBLICATION.md) · [Citation](CITATION.cff)
