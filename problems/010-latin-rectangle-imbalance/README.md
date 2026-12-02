# A Uniform Cubic Lower Bound for Latin Rectangle Imbalance

For a Latin rectangle with a fixed positive number of rows, the total absolute deviation of the pair distances from their mean grows at least as fast as one twelfth of the cube of the column count, to leading order. The finite inequality is **12I ≥ n³ − n − 2kn(n+1)** for k rows and n columns. This improves the published asymptotic lower bounds for each fixed k ≥ 2. For two rows, [Problem 011](../011-two-row-latin-imbalance/README.md) gives a stronger lower bound. The sharp constant remains open. [Li and Ganesh](https://arxiv.org/html/2611.06003v1#S7)

A median split of the first row gives a bounded vector of weights for the absolute-deviation inequality. Its first-row contribution can be evaluated exactly, and the cut-energy identity makes every other row contribute a nonnegative quantity. TrureTuring previously used this identity for the zero-imbalance dimension problem. [Historical scope](solution/PRIORITY.md) · [Manuscript](paper/paper.pdf)

The formal proof starts from rows as permutations and an explicit sum over unordered symbol pairs. The second theorem is the eventual bound for every positive rational tolerance. [Lean theorems](formal/Problem010.lean) · [Verification](formal/VERIFICATION.md) · [Publication record](PUBLICATION.md)
