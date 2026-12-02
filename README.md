# Project Lemma

Project Lemma is an independent research project led by Troy Valiyaparampil. It investigates open mathematical questions using AI to develop arguments and formal proofs. Each investigation records the problem, the proof or certificate, what the literature already establishes, and the roles of the human researcher and AI systems.

[Project Lemma homepage](https://troytsv.github.io/project-lemma/)

<!-- project-lemma public releases -->
**Latest preprint** · 005 · Twenty-Two Outcomes for Chomp on Interval-Generated Numerical Semigroups · [Paper (PDF)](https://github.com/troytsv/project-lemma/releases/download/interval-semigroup-chomp-v1.0.0/interval-semigroup-chomp-v1.0.0.pdf) · [Version 1.0.0](https://github.com/troytsv/project-lemma/releases/tag/interval-semigroup-chomp-v1.0.0)
<!-- end project-lemma public releases -->

## Research index

<!-- project-lemma problem index -->

| Problem | Result | Status |
| --- | --- | --- |
| [001 · The First Mills Number on Fourteen Vertices](problems/001-mills-number-14/README.md) | $M_1(14)=7/23$ | Public preprint, Lean verified, independent peer review pending |
| [002 · Pair Coverings at Ratio 3/10: The Exact Value of C(40, 12, 2)](problems/002-cover-40-12-2/README.md) | C(40,12,2)=16 and the full 3/10 ratio family | [Published v2.0.0](https://github.com/troytsv/project-lemma/releases/tag/cover-40-12-2-v2.0.0), Lean verified |
| [003 · Four-Point Reflection Expansion and Critical Restricted Sumsets in Prime Cyclic Groups](problems/003-four-point-restricted-sums/README.md) | Four progression-free points give at least eight off-diagonal reflections from p = 17. A separate Lean proof verifies the four-point endpoint previously implied by Zhang and Li. | Public preprint, Lean verified, independent peer review pending |
| [004 · Five-point reflection growth and a uniform prime cutoff for critical restricted sumsets](problems/004-sparse-critical-sumsets/README.md) | Five progression-free points give at least 16 reflections at every prime and at least 17 from p = 19. Independent Lean proofs give endpoint exclusions and credit Zhang and Li’s earlier classification of distinct pairs. | Public preprint, Lean verified, independent peer review pending |
| [005 · Twenty-Two Outcomes for Chomp on Interval-Generated Numerical Semigroups](problems/005-interval-semigroup-chomp/README.md) | The 22 bounded-search table entries give nine winning openings for Alice and thirteen wins for Bob. | Lean-verified preprint, independent peer review pending |
| [006 · Nut Graphs of Order 19n with Two Vertex Orbits and Three Edge Orbits](problems/006-nut-graphs-order-19n/README.md) | An odd-cycle family of nut graphs covers fifteen listed orders with two vertex orbits and three edge orbits. | Public preprint, Lean verified, independent peer review pending |
| [007 · Difference Bases in Dihedral Groups of Prime-Square Rotation Order](problems/007-dihedral-difference-bases/README.md) | A lower bound of 2p+1 for odd prime-square rotation orders, attained at p=7. | Public preprint, Lean verified, independent peer review pending |
| [008 · Gap-Vertex Labellings of Generalized Petersen Graphs with Odd Inner Step](problems/008-petersen-gap-labellings/README.md) | The vertex-gap number is three for odd steps k ≥ 3 at odd orders n ≥ 9k, and at all admissible odd orders for steps 3, 5 and 7. | Public preprint, Lean verified, independent peer review pending |
| [009 · Longest Zebra Paths on Four Exceptional Rectangular Boards](problems/009-zebra-paths/README.md) | Exact path maxima of 54, 59, 63 and 133 on the four exceptional boards. | Public preprint, Lean verified, independent peer review pending |
| [010 · A Uniform Cubic Lower Bound for Latin Rectangle Imbalance](problems/010-latin-rectangle-imbalance/README.md) | A fixed-row limit inferior of at least 1/12 for minimum imbalance divided by the cube of the column count. | Public preprint, Lean verified, independent peer review pending |
| [011 · Finite Bounds for Two-Row Latin Rectangle Imbalance](problems/011-two-row-latin-imbalance/README.md) | The limiting minimum imbalance divided by n³ lies between 1047949/9600000 and 256/2187. | Public preprint, Lean verified, independent peer review pending |
| [012 · Cyclic Incidence Error and Five-Cycle Symmetry for a Four-Design on Thirteen Points](problems/012-simple-four-design/README.md) | Every five-set restricts its disjoint four-sets, a single five-cycle is excluded, and the least positive cyclic squared error is six. | Public preprint, Lean verified, independent peer review pending |
| [013 · Halving Affine Triple Designs on Sixteen Points](problems/013-simple-three-design/README.md) | Exactly twelve fixed-action affine index-ten hosts on sixteen points form one isomorphism class. No arbitrary index-five selection exists inside any such host. Unrestricted existence remains open. | Lean-verified preprint |
| [014 · Progression Bounds for Dihedral Difference Bases and the Case of Order 242](problems/014-dihedral-difference-bases-242/README.md) | At group order 242 the minimum is 23 or 24, and exactly 24 with a rotation coset. At rotation order p², a component of a (2p+1)-element basis must leave gaps in any enclosing unit-step progression as p grows. | Preprint v1.0.0, independent peer review pending |
| [015 · The Gap-Vertex Number of Generalized Petersen Graphs with Inner Step Four](problems/015-petersen-gap-step-four/README.md) | Gap-vertex number three for every P(n,4) with n ≥ 9, with a constant minimum outer label outside three small orders. | Lean-verified preprint |
| [016 · The Gap-Vertex Number of Generalized Petersen Graphs](problems/016-petersen-gap-conjecture/README.md) | Complete vertex-gap classification for every generalized Petersen graph, settling Sundarrajan and Murugan’s Conjecture 4.1. | Public preprint, Lean verified, independent peer review pending |
| [017 · Uniqueness at the First Mills Number on Fourteen Vertices](problems/017-mills-14-extremizers/README.md) | Every optimal real weighting is Barker’s fourteen-vertex split-plane construction up to relabeling. All integral equality cases are its uniform replications. | Lean-verified preprint |
| [018 · An Exact Eventual Formula for Pair Coverings with Fourteen Blocks](problems/018-fourteen-block-deficits/README.md) | The fourteen-block formula holds from capacity 91, with thirteen tests left for the least threshold. Covering 364 points at capacity 111 requires 15 blocks. | Lean-verified preprint |

<!-- end project-lemma problem index -->

## Research highlights

### Problem 016 · How many labels do generalized Petersen graphs need?

Give each vertex a numerical label. Its *gap* is the largest label among its neighbours minus the smallest. How many labels are needed to give adjacent vertices different gaps? Problem 008 treated several families with odd inner steps, and Problem 015 settled step four. Problem 016 completes Sundarrajan and Murugan’s Conjecture 4.1 for every generalized Petersen graph $P(n,k)$ with $1\le k<n/2$.

The minimum is **four** for $P(3,1)$ and $P(6,2)$, **two** when $n$ is even and $k$ is odd, and **three** in every other case. Sundarrajan and Murugan proved the two-label case and both exceptions. Problem 016 supplies the missing three-label constructions. [Paper and source archive](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.0) · [Lean proof](problems/016-petersen-gap-conjecture/formal/Problem016.lean)

### Problem 011 · How evenly can two rows space every pair of symbols?

Arrange the same $n$ symbols in two rows, with a different symbol in each column. For each pair of symbols, add their distances in the two rows. The imbalance is the sum of the absolute differences between these totals and their mean. Version 3 proves a stronger lower bound for every positive multiple of 48. Combined with Li and Ganesh’s convergence theorem and the earlier upper bound, it places the limiting minimum imbalance divided by $n^3$ between **0.10916 and 0.11706**. The exact limit remains open. [Version 3 paper and certificates](https://github.com/troytsv/project-lemma/releases/tag/two-row-latin-imbalance-v3.0.0) · [What Lean verifies](problems/011-two-row-latin-imbalance/formal/VERIFICATION.md)

### Problems 001 and 002 · How much storage does pair coverage require?

If every pair of data items must share a machine, what fraction of the data must the busiest of fourteen machines store? Problem 001 proves the optimum is **7/23**, settling the $q=3$ case of Füredi’s conjecture. Colin Barker’s 2008 construction attains that fraction. The preprint proves that every arrangement needs at least that much storage on some machine. [Problem 001 preprint](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.0) · [Proof and covering-number consequences](problems/001-mills-number-14/README.md)

**Problem 002.** How many 12-element blocks cover every pair of 40 points? A known construction uses sixteen. The preprint proves that fifteen cannot suffice and classifies the covering number at every positive scale with the same 3/10 ratio. All 42 Lean theorem contracts passed the exact-source hosted replay. [Public preprint v2.0.0](https://github.com/troytsv/project-lemma/releases/tag/cover-40-12-2-v2.0.0) · [Verification record](problems/002-cover-40-12-2/formal/VERIFICATION.md)

## Research practice

Each investigation identifies the exact statement proved, credits earlier constructions and theorems, and records which claims Lean checks. The numbered directories include instructions for replaying proofs and computational certificates. Publication records report independent peer-review status. [Research directory](problems/README.md) · [Research methodology](CONTRIBUTING.md#novelty-during-research) · [AI contributions](AI_DISCLOSURE.md)

To report a correction or an earlier result, open a GitHub issue with the problem number, the statement in question and a reference or counterexample. [GitHub Issues](https://github.com/troytsv/project-lemma/issues) · [Contribution guide](CONTRIBUTING.md) · [Licensing](LICENSING.md) · [Publication workflow](tools/skills/project-lemma-publication/SKILL.md)
