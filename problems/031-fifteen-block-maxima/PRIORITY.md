# Earlier bounds and the two remaining orders

Review date · 21 December 2026

For fixed block capacity $k$, the inequality $C(v,k,2)\le15$ is equivalent to $v\le N(k)$ when $2\le k\le v$. One may enlarge short blocks to size $k$ and discard duplicates. In the other direction, an indexed list can be padded with empty blocks. The same question asks whether the edges of the complete graph on $v$ vertices can be covered with fifteen cliques of order at most $k$.

## The closest results

[Paper 022, Theorem 1](https://hexagonmath.org/2612.04150v2) proves $N(k)\le27k/8$, with equality exactly for positive multiples of 24, and gives the formula for $k\ge27$. Jan de Heer and Steve Muir had already exhibited its optimal fractional ratio in a covering of 81 points by fifteen blocks of size 24, recorded on 16 March 2011. The integer ceiling alone permits both 57 points at capacity 17 and 87 at capacity 26.

The [structural theorem in that paper](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.4), Theorem 3, allows at most nine different four-element membership patterns when $31v\ge104k$. For $(v,k)=(57,17)$ the left side is short by one, and for $(87,26)$ by seven. Even nine patterns would permit 87 at the level of the rounding inequality. Here [Theorem 4](paper/paper.pdf#page=2) works at $26v\ge87k$ and recovers the arrangement of the patterns. [Section 3](paper/paper.pdf#page=3) then rules out fitting the remaining 42 points into that arrangement.

[Paper 001, Theorem 1](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.4) gives $7v\le23k$ with fourteen blocks for these orders, excluding fourteen at both. [Paper 018](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v5.0.4) determines the fourteen-block side of the transition. The construction rows with fewer than sixteen blocks at other capacities are included to give the whole list. In particular, [Paper 002](https://github.com/troytsv/project-lemma/releases/tag/cover-40-12-2-v2.0.4) already settles the exclusions at $(10,3),(20,6),(40,12)$ and [Paper 027](https://github.com/troytsv/project-lemma/releases/tag/cover-23-7-2-v1.0.0) at $(23,7)$. The [exact dependencies](checks/README.md#the-two-earlier-exclusions) are separate from Theorem 1.

## Construction history

- **Capacity 17.** In [Daniel Gordon’s La Jolla Coverings Repository, version 1.2.1](https://doi.org/10.5281/zenodo.24119701), the history in `coverdata.json` credits Michael Dambmann with 15 blocks on 56 points on 22 December 2008 and 16 on 57 points on 31 December 2008. A different 16-block entry on 57 points, dated 7 October 2013, restricts Flavio Perona’s 58-point covering of 4 October 2013. We use the latter covering in Table 3.
- **Successor table.** The [Covering Repository, $k=17$ and $t=m=2$](https://www.coveringrepository.com/systems.aspx?k=17&m=2&t=2) listed bounds 14–15 at 56 and 14–16 at 57 and 58 on the review date. The [entry history for 57](https://www.coveringrepository.com/history.aspx?id=110073) showed the 2013 restriction and Dambmann’s earlier 17-block entry. The 2008 attribution for **16** comes from Gordon’s archive. The selector checked went only up to $k=25$.
- **Capacity 26.** The [sixteen-block construction in Paper 022](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.4) uses fourteen of the membership types in de Heer and Muir’s 55-point design of 1 May 2010. Adding its step and remainder 10 gives $55+34=89$ points at capacity $16+10=26$. The lists in Table 3 realize this upper bound on the number of blocks for 87 by deleting two points. The 86-point lower construction uses the fifteen-block array of Paper 022 with the smaller target order.
- **Capacity 21.** The 70-point construction is known. The [earlier certificate comparison](https://github.com/troytsv/project-lemma/blob/mills-14-v1.0.4/problems/001-mills-number-14/certificates/README.md) records the IRSI, Meliwat and Quantavane designs. The [block check](checks/designs.py) gives the exact permutation matching Arhan Canli’s list to the case $h=4$ of Section 4.2. The same pattern with changed multiplicities works for $h=2,3$.

The new lower bounds on the covering numbers concern the impossibility of **fifteen** blocks at 57 and 87. The paper also determines the first uninterrupted capacity range, proves sharp compatibility and occurrence thresholds for the ninth pattern, and gives fifteen-block constructions at both orders when one place may move between blocks.

## Extent of the search

We checked the parameters in both covering-number and maximum-order notation. The search included Mills numbers, fractional matchings in intersecting families, data limits for all-to-all comparison and fixed-block clique coverings. [Hall, Horsley and Stinson, Lemmas 3.1(b) and 3.4](https://arxiv.org/abs/2309.00213v1) relate the data limit to the fractional problem. [Gippini Requeijo, Theorem 1](https://arxiv.org/pdf/2610.31696v1#page=2) treats other parameters by a local analysis. We also checked [Gordon’s update list](https://dmgordon.org/AI_Results/), [Hexagon](https://hexagonmath.org/) and public records of formal results. The [asymptotic covering problem](https://www.openproblemgarden.org/op/covering_designs) holds block size and subset size fixed while the number of points grows.

The sources checked did not yield an earlier exclusion of either order with fifteen blocks or the complete formula including its one exception. This comparison makes no priority claim for each individual small value.
