# Project Lemma

Project Lemma is an independent research project led by Troy Valiyaparampil. It investigates open mathematical questions using AI to develop arguments and formal proofs. Each investigation records the problem, the proof or certificate, what the literature already establishes, and the roles of the human researcher and AI systems.

[Project Lemma homepage](https://troytsv.github.io/project-lemma/)

<!-- project-lemma public releases -->
**Latest preprint** · 016 · The Gap-Vertex Number of Generalized Petersen Graphs · [Paper (PDF)](https://github.com/troytsv/project-lemma/releases/download/petersen-gap-conjecture-v1.0.0/petersen-gap-conjecture-v1.0.0.pdf) · [Version 1.0.0](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.0)
<!-- end project-lemma public releases -->

## Research index

<!-- project-lemma problem index -->

| Problem | Result | Status |
| --- | --- | --- |
| [001 · The First Mills Number on Fourteen Vertices](problems/001-mills-number-14/README.md) | $M_1(14)=7/23$ | Public preprint, Lean verified, independent peer review pending |
| [002 · Pair Coverings at Ratio 3/10: The Exact Value of C(40, 12, 2)](problems/002-cover-40-12-2/README.md) | C(40,12,2)=16 and the full 3/10 ratio family | Lean verified, local review v2.0.0, publication pending |
| [003 · Four-Point Reflection Expansion and Critical Restricted Sumsets in Prime Cyclic Groups](problems/003-four-point-restricted-sums/README.md) | A sharp eight-reflection bound excludes the upper endpoint for four-point critical restricted sumsets. | Public preprint, Lean verified, independent peer review pending |
| [004 · Five-point reflection growth and a uniform prime cutoff for critical restricted sumsets](problems/004-sparse-critical-sumsets/README.md) | Five progression-free points give at least 16 reflections at every prime and at least 17 from p = 19. One absolute prime cutoff excludes the critical endpoint for every set size of at least five. | Public preprint, Lean verified, independent peer review pending |
| [006 · Nut Graphs of Order 19n with Two Vertex Orbits and Three Edge Orbits](problems/006-nut-graphs-order-19n/README.md) | An odd-cycle family of nut graphs covers fifteen listed orders with two vertex orbits and three edge orbits. | Public preprint, Lean verified, independent peer review pending |
| [007 · Difference Bases in Dihedral Groups of Prime-Square Rotation Order](problems/007-dihedral-difference-bases/README.md) | A lower bound of 2p+1 for odd prime-square rotation orders, attained at p=7. | Public preprint, Lean verified, independent peer review pending |
| [008 · Gap-Vertex Labellings of Generalized Petersen Graphs with Odd Inner Step](problems/008-petersen-gap-labellings/README.md) | The vertex-gap number is three for odd steps k ≥ 3 at odd orders n ≥ 9k, and at all admissible odd orders for steps 3, 5 and 7. | Public preprint, Lean verified, independent peer review pending |
| [009 · Longest Zebra Paths on Four Exceptional Rectangular Boards](problems/009-zebra-paths/README.md) | Exact path maxima of 54, 59, 63 and 133 on the four exceptional boards. | Public preprint, Lean verified, independent peer review pending |
| [010 · A Uniform Cubic Lower Bound for Latin Rectangle Imbalance](problems/010-latin-rectangle-imbalance/README.md) | A fixed-row limit inferior of at least 1/12 for minimum imbalance divided by the cube of the column count. | Public preprint, Lean verified, independent peer review pending |
| [011 · Finite Bounds for Two-Row Latin Rectangle Imbalance](problems/011-two-row-latin-imbalance/README.md) | The limiting minimum imbalance divided by n³ lies between 1047949/9600000 and 256/2187. | Public preprint, Lean verified, independent peer review pending |
| [012 · Cyclic Incidence Error and Five-Cycle Symmetry for a Four-Design on Thirteen Points](problems/012-simple-four-design/README.md) | Every five-set restricts its disjoint four-sets, a single five-cycle is excluded, and the least positive cyclic squared error is six. | Public preprint, Lean verified, independent peer review pending |
| [014 · Progression Bounds for Dihedral Difference Bases and the Case of Order 242](problems/014-dihedral-difference-bases-242/README.md) | At group order 242 the minimum is 23 or 24, and exactly 24 with a rotation coset. At rotation order p², a component of a (2p+1)-element basis must leave gaps in any enclosing unit-step progression as p grows. | Preprint v1.0.0, independent peer review pending |
| [015 · The Gap-Vertex Number of Generalized Petersen Graphs with Inner Step Four](problems/015-petersen-gap-step-four/README.md) | Gap-vertex number three for every P(n,4) with n ≥ 9, with a constant minimum outer label outside three small orders. | Lean-verified preprint |
| [016 · The Gap-Vertex Number of Generalized Petersen Graphs](problems/016-petersen-gap-conjecture/README.md) | Complete vertex-gap classification for every generalized Petersen graph, settling Sundarrajan and Murugan’s Conjecture 4.1. | Public preprint, Lean verified, independent peer review pending |

<!-- end project-lemma problem index -->

### Problem 001: The First Mills Number on Fourteen Vertices

How little data can the busiest of fourteen machines store if each pair of data items must share a machine? The optimal fraction is **7/23**. In extremal combinatorics this gives $L(14)=M_1(14)=7/23$. Equivalently, the maximum fractional matching number of an intersecting hypergraph on fourteen vertices is **23/7**.

The theorem establishes the $q=3$ case of Füredi’s 1990 conjecture. Barker supplied an attaining construction in 2008. Our literature review located no earlier proof of the matching universal bound. Historical priority remains open to correction.

The theorem gives $C(70,21,2)=C(33,10,2)=C(43,13,2)=15$. For every positive integer $n$, it gives $C(70n,21n,2)=15$ with the published construction. The companion equality $C(69n,21n,2)=14$ follows from Barker’s construction and an incidence count. The supplementary data distinguish prior bounds from consequences of the sharp inequality.

**Public research preprint · Version 1.0.0 · 25 November 2026.** Formally verified in Lean 4. Independent peer review remains pending.

[Read the paper](problems/001-mills-number-14/paper/paper.pdf) · [Inspect the Lean proof](problems/001-mills-number-14/formal/VERIFICATION.md) · [Construction certificates](problems/001-mills-number-14/certificates/README.md) · [Reproduce the checks](problems/001-mills-number-14/README.md) · [Supplementary results](problems/001-mills-number-14/results/README.md)

### Problem 002 · Pair Coverings at Ratio 3/10: The Exact Value of C(40, 12, 2)

The 30 November 2026 local review (v2.0.0) records 42 passing Lean theorem contracts, including the exact covering number, the classification at every positive scale and the scaled bipartite covering theorem. Publication is pending. [Local manuscript](problems/002-cover-40-12-2/paper/paper.pdf) · [Investigation and replay](problems/002-cover-40-12-2/README.md)

## Research practice

We look for questions whose status can be checked against primary sources. A proof establishes a mathematical statement. A literature search addresses priority. Formal verification and explicit construction certificates give readers ways to check the reasoning independently. Each problem reports which checks ran and whether the work has received peer review.

We revisit prior work when a significant new claim emerges and at each research checkpoint. We cite applicable earlier theorems and direct further work toward the remaining mathematical question. [Research methodology](CONTRIBUTING.md#novelty-during-research)

Independent scrutiny, corrections and references to earlier work are welcome through [GitHub Issues](https://github.com/troytsv/project-lemma/issues). Identify the problem number and the statement or source involved. [Research directory](problems/README.md) · [AI contributions](AI_DISCLOSURE.md) · [Licensing](LICENSING.md) · [How to contribute](CONTRIBUTING.md)

The [Project Lemma publication skill](tools/skills/project-lemma-publication/SKILL.md) contains the maintainer workflow for preparing, publishing, auditing and disseminating an investigation.
