# Finite bounds for two-row Latin rectangle imbalance

Place the same n symbols in two rows, once per row and in different columns in the two rows. For each unordered pair, add its horizontal distances in the two rows. These sums have mean 2(n+1)/3. Write I for the sum of their absolute deviations from that mean. How small can I be?

[Paper 011, Theorem 1](https://troytsv.github.io/project-lemma/papers/011/paper.pdf) gives the first inequality below. The earlier nine-block construction, retained in this edition, gives the second.

| Width | Quantifier | Bound |
| --- | --- | --- |
| n = 48q, q ≥ 1 | Every rectangle | I/n³ + 2(n+1)/(3n²) ≥ 1047949/9600000 |
| n ≥ 20 | Some rectangle | I ≤ (256/2187)n³ + 53n² |

The [Challenge](Latin011Comparator/Challenge.lean) states these bounds on the two permutations taking symbols to columns. Injectivity across rows rules out putting a symbol in the same column twice. A third statement gives the lower estimate within every positive rational tolerance at all sufficiently large multiples of 48. The [Solution](Latin011Comparator/Solution.lean) applies the original rectangle proofs to these explicit data.

**What this implies.** If Mₙ is the minimum, [Li and Ganesh, Proposition 10](https://arxiv.org/html/2611.06003v1#S8) establish convergence of Mₙ/n³. The subsequence of multiples of 48 therefore has that same limit. The finite bounds place it in [1047949/9600000, 256/2187]. Convergence is an external result. The exact limit and a minimizing permuton remain open.

**How the certificate works.** Choose two symbols independently and uniformly, allowing equality. Divide their two horizontal distances by n to get a and b. The average of max(2/3−a−b, 0) is at most I/n³ + 2(n+1)/(3n²). The correction accounts for equal draws. The [integer tables](Latin011/ShortfallTables.lean) describe a piecewise bilinear lower bound for this function on a 48 by 48 mesh. On the 32 cells cut by the line a+b=2/3, the proof checks an extra diagonal inequality because corner tests alone can fail. Two single-variable terms have known averages from the permutation property. The remaining terms use ten periodic waves and 22 weighted pairs of correlations. Their averages are nonnegative by a sum-of-squares argument. The [proof](Latin011/FullShortfall.lean) combines these estimates.

For the [upper bound](Latin011/Interval011.lean), permute nine blocks of even width and swap adjacent entries inside the blocks. A cyclic shift on 2 to 19 extra symbols covers every remaining width without putting a symbol in the same column twice.

**Provenance.** [Paper 010](https://troytsv.github.io/project-lemma/papers/010/) supplies four proof modules including the rectangle model and the earlier fixed-height work. TrureTuring previously used signed cuts for perfect balance. Positive-definite auxiliary functions have an established history in energy bounds, including [Cohn and Kumar](https://arxiv.org/abs/math/0607446). The two-row certificate uses the prescribed rank distributions. See [prior results and search limits](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/011-two-row-latin-imbalance/solution/PRIORITY.md) and the [metadata](formalization.yaml).

Troy Valiyaparampil directed this work. OpenAI Codex systems developed the proofs, performed computations, formalized the results, drafted the paper and prepared this port. GPT-6.2 Sol checked coefficients and normalizations and formalized cyclic correlations and rank averages.

**Build.** From this directory use Lean 4.36.0 with the pinned dependencies. Run `lake exe cache get` and then `lake build Latin011Comparator.Challenge Latin011Comparator.Solution`. The two modules compile separately. Only Challenge has exercise placeholders. The [comparison file](comparator.json) names all three declarations.
