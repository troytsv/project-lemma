# Finite Bounds for Two-Row Latin Rectangle Imbalance

How close can all symbol pairs come to the same total distance in two rows? For $n\ge 2$, take two permutations of $n$ symbols that differ in every column. For each unordered pair, add its distances in the two rows. Let $M_n$ be the least possible sum of the absolute deviations of these totals from their mean $2(n+1)/3$.

By [Li and Ganesh, Proposition 10](https://arxiv.org/html/2611.06003v1#S8), $M_n/n^3$ converges. Its limit lies in **[1047949/9600000, 256/2187]**. The exact value remains open.

Theorem 1 gives the finite lower bound for every positive multiple of 48. At these orders the integer certificate controls both the corners of each mesh cell and the diagonal where the shortfall changes slope. Figure 1 shows why checking only the corners fails, using two symbols in a 96-column rectangle. [Certificate and evaluator](certificate/check.py) · [Controls](certificate/controls.py)

The lower endpoint exceeds 5/48 by 15983/3200000. Here 5/48 is the ceiling of the median and tail estimate in [Version 2 of Project Lemma 011](https://github.com/troytsv/project-lemma/releases/tag/two-row-latin-imbalance-v2.0.0) even if its penalty is dropped. That version gave 2999/32400 and the upper bound from the nine-block construction. [Project Lemma 010](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-imbalance-v1.0.0) gives 1/12 for each fixed row count. [Original 011](https://github.com/troytsv/project-lemma/releases/tag/two-row-latin-imbalance-v1.0.0) · [Prior results](solution/PRIORITY.md)

Lean verifies Theorem 1 and its consequence for every positive rational tolerance at all sufficiently large orders divisible by 48. The earlier constructions give $M_n\le(256/2187)n^3+2n^2$ for positive multiples of 18 and $M_n\le(256/2187)n^3+53n^2$ for all $n\ge20$. The full limit uses the convergence theorem cited above.

[Version 3.0.6](https://github.com/troytsv/project-lemma/releases/tag/two-row-latin-imbalance-v3.0.6) (28 December 2026) · [Manuscript](paper/paper.pdf) · [Statements](Statement.lean) · [Verification](formal/VERIFICATION.md) · [Citation](CITATION.cff) · [Publication record](PUBLICATION.md)
