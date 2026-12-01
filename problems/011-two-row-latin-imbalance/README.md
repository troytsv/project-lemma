# Finite Bounds for Two-Row Latin Rectangle Imbalance

How evenly can two permutations space every pair of symbols when the two rows must differ in every column? Let $M_n$ be the least sum, over distinct unordered symbol pairs, of the absolute deviation of the two-row distance from its mean $2(n+1)/3$. The limiting value of $M_n/n^3$ lies in **[29/324, 256/2187]**, approximately **[0.08951, 0.11706]**. Finding its exact value remains open. [Preprint](paper/paper.pdf) · [Versioned release](https://github.com/troytsv/project-lemma/releases/tag/two-row-latin-imbalance-v1.0.0)

The proof caps the second-row distance to retain its positive tail in the lower bound. The upper construction permutes nine blocks of columns and swaps adjacent positions inside each block. A short cyclic extension covers all sizes from 20 onward. Lean proves both finite bounds and their joint eventual form. The existence of the limit comes from Li and Ganesh. [Proof and bibliography](paper/paper.tex) · [Preceding work](solution/PRIORITY.md) · [Li and Ganesh, Proposition 10](https://arxiv.org/html/2611.06003v1#S8)

The source distribution includes the proof modules, independent statement contracts, exact integer checks and pinned dependencies. Independent human peer review is pending. [Replay instructions](formal/VERIFICATION.md) · [Citation](CITATION.cff) · [Publication record](PUBLICATION.md)
