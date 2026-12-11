# Project Lemma

I’m Troy Valiyaparampil. Project Lemma is my independent research project in combinatorics. The papers below cover questions about graphs, designs, games, and sets of numbers. Each numbered folder explains the result and includes the paper, the proof, and instructions for checking it. [Project homepage](https://troytsv.github.io/project-lemma/) · [How I use AI](AI_DISCLOSURE.md)

<!-- project-lemma public releases -->
**Latest preprint** · 016 · The Gap-Vertex Number of Generalized Petersen Graphs · [Paper (PDF)](https://github.com/troytsv/project-lemma/releases/download/petersen-gap-conjecture-v1.0.1/petersen-gap-conjecture-v1.0.1.pdf) · [Version 1.0.1](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.1)
<!-- end project-lemma public releases -->

## Research index

<!-- project-lemma problem index -->

| Problem | Result | Status |
| --- | --- | --- |
| [001 · The First Mills Number on Fourteen Vertices](problems/001-mills-number-14/README.md) | If every pair of data items must share one of fourteen machines, some machine must store at least 7/23 of the data. Barker’s construction attains this bound. | [Preprint v1.0.0](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.0) |
| [002 · Pair Coverings at Ratio 3/10: The Exact Value of C(40, 12, 2)](problems/002-cover-40-12-2/README.md) | Sixteen blocks of size 12 are necessary and sufficient to cover all pairs on 40 points. The paper also gives the minimum at every positive scale with the same ratio. | [Preprint v2.0.0](https://github.com/troytsv/project-lemma/releases/tag/cover-40-12-2-v2.0.0) |
| [003 · Four-Point Reflection Expansion and Critical Restricted Sumsets in Prime Cyclic Groups](problems/003-four-point-restricted-sums/README.md) | Four progression-free points give at least eight off-diagonal reflections from p = 17. A separate Lean proof verifies the four-point endpoint previously implied by Zhang and Li. | [Preprint v1.0.1](https://github.com/troytsv/project-lemma/releases/tag/four-point-restricted-sums-v1.0.1) |
| [004 · Five-point reflection growth and a uniform prime cutoff for critical restricted sumsets](problems/004-sparse-critical-sumsets/README.md) | Five progression-free points give at least 16 reflections at every prime and at least 17 from p = 19. Independent Lean proofs give endpoint exclusions and credit Zhang and Li’s earlier classification of distinct pairs. | [Preprint v2.0.1](https://github.com/troytsv/project-lemma/releases/tag/sparse-critical-sumsets-v2.0.1) |
| [005 · Twenty-Two Outcomes for Chomp on Interval-Generated Numerical Semigroups](problems/005-interval-semigroup-chomp/README.md) | Of 22 games in García-Marco and Knauer’s table, the first player wins nine and the second player wins thirteen. | [Preprint v1.0.0](https://github.com/troytsv/project-lemma/releases/tag/interval-semigroup-chomp-v1.0.0) |
| [006 · Nut Graphs of Order 19n with Two Vertex Orbits and Three Edge Orbits](problems/006-nut-graphs-order-19n/README.md) | The construction gives nut graphs on 19n vertices for every odd n ≥ 3 and covers fifteen orders listed by Rozman and Šparl. | [Preprint v1.0.0](https://github.com/troytsv/project-lemma/releases/tag/nut-graphs-order-19n-v1.0.0) |
| [007 · Difference Bases in Dihedral Groups of Prime-Square Rotation Order](problems/007-dihedral-difference-bases/README.md) | For an odd prime p, a difference basis for the symmetries of a regular p²-gon needs at least 2p+1 elements. For the 49-gon, the minimum is 15. | [Preprint v1.0.0](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-v1.0.0) |
| [008 · Gap-Vertex Labellings of Generalized Petersen Graphs with Odd Inner Step](problems/008-petersen-gap-labellings/README.md) | The vertex-gap number is three for odd steps k ≥ 3 at odd orders n ≥ 9k, and at all admissible odd orders for steps 3, 5 and 7. | [Preprint v1.0.0](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-labellings-v1.0.0) |
| [009 · Longest Zebra Paths on Four Exceptional Rectangular Boards](problems/009-zebra-paths/README.md) | A zebra moves two squares in one direction and three in the other. Its longest paths visit 54 squares on 5×11, 59 on 5×12, 63 on 5×13, and 133 on 15×9. | [Preprint v1.0.0](https://github.com/troytsv/project-lemma/releases/tag/zebra-paths-v1.0.0) |
| [010 · A Uniform Cubic Lower Bound for Latin Rectangle Imbalance](problems/010-latin-rectangle-imbalance/README.md) | With a fixed number of rows, the minimum imbalance grows at least as fast as one twelfth of the cube of the column count, to leading order. | [Preprint v1.0.0](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-imbalance-v1.0.0) |
| [011 · Finite Bounds for Two-Row Latin Rectangle Imbalance](problems/011-two-row-latin-imbalance/README.md) | The limiting minimum imbalance divided by n³ lies between 1047949/9600000 and 256/2187. | [Preprint v3.0.0](https://github.com/troytsv/project-lemma/releases/tag/two-row-latin-imbalance-v3.0.0) |
| [012 · Cyclic Incidence Error and Five-Cycle Symmetry for a Four-Design on Thirteen Points](problems/012-simple-four-design/README.md) | In a proposed four-design on thirteen points, no symmetry can cycle five points and fix the other eight. For cyclic families the smallest positive squared incidence error is six. | [Preprint v1.0.0](https://github.com/troytsv/project-lemma/releases/tag/simple-four-design-v1.0.0) |
| [013 · Halving and Intersection Restrictions for Triple Designs on Sixteen Points](problems/013-simple-three-design/README.md) | Can eighty distinct seven-point blocks cover every triple on sixteen points exactly five times? Any two different blocks in a solution share at most five points, so deleting any three points leaves eighty different sets. Existence remains open. | [Preprint v6.0.0](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v6.0.0) |
| [014 · Progression Bounds for Dihedral Difference Bases and the Case of Order 242](problems/014-dihedral-difference-bases-242/README.md) | A difference basis for the symmetries of a regular 121-gon needs 23 or 24 elements. If its rotation exponents form a coset of the order-eleven subgroup, the minimum is 24. | [Preprint v1.0.0](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-242-v1.0.0) |
| [015 · The Gap-Vertex Number of Generalized Petersen Graphs with Inner Step Four](problems/015-petersen-gap-step-four/README.md) | Gap-vertex number three for every P(n,4) with n ≥ 9, with a constant minimum outer label outside three small orders. | [Preprint v1.0.0](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-step-four-v1.0.0) |
| [016 · The Gap-Vertex Number of Generalized Petersen Graphs](problems/016-petersen-gap-conjecture/README.md) | Complete vertex-gap classification for every generalized Petersen graph, settling Sundarrajan and Murugan’s Conjecture 4.1. | [Preprint v1.0.1](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.1) |
| [017 · Uniqueness at the First Mills Number on Fourteen Vertices](problems/017-mills-14-extremizers/README.md) | At the optimum, the edges of positive weight and their weights agree with Barker’s fourteen-vertex construction up to relabelling. | [Preprint v1.0.0](https://github.com/troytsv/project-lemma/releases/tag/mills-14-extremizers-v1.0.0) |
| [018 · An Exact Eventual Formula for Pair Coverings with Fourteen Blocks](problems/018-fourteen-block-deficits/README.md) | The fourteen-block formula holds at every capacity of 91 or more. Thirteen smaller capacities determine the least threshold. Covering all pairs on 364 points with blocks of size 111 takes 15 blocks. | [Preprint v4.0.0](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v4.0.0) |
| [019 · Reflections of Six Progression-Free Integers](problems/019-six-point-reflections/README.md) | Six integers with no three in arithmetic progression determine at least 26 reflections. Exactly four sets attain the minimum up to translation and scaling. | Version 1.0.0 release candidate |

<!-- end project-lemma problem index -->

## Research highlights

### Problem 016 · How many labels do generalized Petersen graphs need?

Give each vertex a numerical label. Its *gap* is the largest label among its neighbours minus the smallest. How many labels are needed to give adjacent vertices different gaps? Problem 008 treated several families with odd inner steps, and Problem 015 settled step four. Problem 016 completes Sundarrajan and Murugan’s Conjecture 4.1 for every generalized Petersen graph $P(n,k)$ with $1\le k<n/2$.

The minimum is **four** for $P(3,1)$ and $P(6,2)$, **two** when $n$ is even and $k$ is odd, and **three** in every other case. Sundarrajan and Murugan proved the two-label case and both exceptions. Problem 016 supplies the missing three-label constructions. [Paper and source archive](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.1) · [Lean proof](problems/016-petersen-gap-conjecture/formal/Problem016.lean)

### Problem 011 · How evenly can two rows space every pair of symbols?

Arrange the same $n$ symbols in two rows, with a different symbol in each column. For each pair of symbols, add their distances in the two rows. The imbalance is the sum of the absolute differences between these totals and their mean. Version 3 proves a stronger lower bound for every positive multiple of 48. Combined with Li and Ganesh’s convergence theorem and the earlier upper bound, it places the limiting minimum imbalance divided by $n^3$ between **0.10916 and 0.11706**. The exact limit remains open. [Version 3 paper and certificates](https://github.com/troytsv/project-lemma/releases/tag/two-row-latin-imbalance-v3.0.0) · [What Lean verifies](problems/011-two-row-latin-imbalance/formal/VERIFICATION.md)

### Problems 001 and 002 · How much storage does pair coverage require?

If every pair of data items must share a machine, what fraction of the data must the busiest of fourteen machines store? Problem 001 proves the optimum is **7/23**, settling the $q=3$ case of Füredi’s conjecture. Colin Barker’s 2008 construction attains that fraction. The preprint proves that every arrangement needs at least that much storage on some machine. [Problem 001 preprint](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.0) · [Proof and covering-number consequences](problems/001-mills-number-14/README.md)

**Problem 002.** How many 12-element blocks cover every pair of 40 points? A known construction uses sixteen. The preprint proves that fifteen cannot suffice and classifies the covering number at every positive scale with the same 3/10 ratio. The release includes the proof and a check of all 42 formal statements. [Public preprint v2.0.0](https://github.com/troytsv/project-lemma/releases/tag/cover-40-12-2-v2.0.0) · [Verification record](problems/002-cover-40-12-2/formal/VERIFICATION.md)

## Research practice

Lean is a proof assistant that checks a mathematical statement against a formal proof. The paper explains the argument, and its verification notes identify the statements Lean checked. Each investigation also cites the earlier work it builds on. [Research directory](problems/README.md) · [How prior work is checked](CONTRIBUTING.md#novelty-during-research)

To report a correction or an earlier result, open a GitHub issue with the problem number, the statement in question and a reference or counterexample. [GitHub Issues](https://github.com/troytsv/project-lemma/issues) · [Contribution guide](CONTRIBUTING.md) · [Licensing](LICENSING.md) · [Publication workflow](tools/skills/project-lemma-publication/SKILL.md)
