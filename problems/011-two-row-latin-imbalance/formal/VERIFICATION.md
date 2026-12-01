# Verification and reproduction

The release contains four unchanged Lean modules from Project Lemma 010 in `upstream010/` and twenty-four Problem 011 modules. The original software and formal proofs are under the repository MIT license. Mathlib and Lean are obtained separately under their upstream licenses. The manuscript and original documentation use CC BY 4.0. [Problem 010 source](https://github.com/troytsv/project-lemma/tree/latin-rectangle-imbalance-v1.0.0/problems/010-latin-rectangle-imbalance/formal) · [Licensing](../../../LICENSING.md)

| Claim | Declaration |
| --- | --- |
| Nonnegative signed energy for a capped line distance with a minus sign | `LatinTail.capped_nonneg` |
| Finite lower bound with unordered pairs and physical center expanded | `LatinTail.two_row_finite` |
| Eventual lower bound for every rectangle | `LatinTail.two_row_eventual` |
| Construction and finite upper bound at each positive multiple of 18 | `LatinTail.construction_bound` |
| Arbitrarily large upper-bound witnesses | `LatinTail.two_row_upper_frequently` |
| Auxiliary signed four-by-four grid of energy −2/3 and zero marginal sums | `LatinVariation.negative_grid` |
| Physical upper bound with error 53n² for every n ≥ 20 | `LatinTail.upper_with_padding` |
| Version 1 simultaneous lower and upper estimates at every sufficiently large size | `LatinTail.two_row_interval_eventual` |
| Pointwise penalty when the cap is below the mean | `LatinTail.shifted_minorant` |
| Total triangular-kernel cost of ordered pairs crossing the endpoint bands | `LatinTail.endpoint_penalty` |
| Finite lower bound for every admissible integer cap and allowance, with the physical sum expanded | `LatinTail.shifted_finite_bound` |
| Simultaneous interval with lower endpoint 2999/32400 at all sufficiently large sizes | `LatinTail.shifted_interval_eventual` |
| Ordered physical shortfall, including the diagonal | `LatinFullKernel.normalized_shortfall_le` |
| Exact triangular rank average on positive multiples of the mesh size | `LatinFullKernel.rankInterp_mean` |
| Nonnegative product of two cyclic rank autocorrelations | `LatinFullKernel.rank_product` |
| Finite physical lower bound at every positive order 48q | `LatinFullKernel.full_shortfall_bound` |
| Lower bound with every positive rational tolerance on those orders | `LatinFullKernel.full_shortfall_eventual` |

The five new contracts are accompanied by kernel-checked correlations, integer vertex checks and a separate cut-cell proof. The finite physical statement has no certificate hypothesis. Convergence from Li and Ganesh extends its limiting coefficient to the full sequence. The independent Python evaluator integrates by cell and rejects six mutations; additional controls cover an interior cut-diagonal failure and fifteen finite rectangles.

The rectangle stores two symbol-to-column permutations and requires each symbol to occupy distinct columns across the two rows. For each positive rational tolerance, the joint theorem quantifies universally over rectangles in the lower estimate and provides a rectangle for the upper estimate. The grid calculation is independent of these inequalities. The limit theorem used in the manuscript is Li and Ganesh's Proposition 10. [Rectangle model](upstream010/Rectangle.lean) · [Statement contracts](theorem-contracts.json) · [Li and Ganesh](https://arxiv.org/html/2611.06003v1#S8)

Run from this formal directory with Lean 4.36.0, Lake and Python 3. The checked-in Lake manifest pins Mathlib and its dependencies.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Algebra.BigOperators.Intervals Mathlib.Algebra.BigOperators.Fin Mathlib.Data.Rat.Cast.Order Mathlib.Order.Interval.Finset.Nat Mathlib.Logic.Equiv.Fin.Basic Mathlib.Logic.Equiv.Fin.Rotate Mathlib.Data.ZMod.Basic
lake env python3 -B replay.py
python3 -B ../check_lower.py
python3 -B ../check_upper.py
python3 -B ../check_shifted.py
python3 -B ../certificate/controls.py
```

The replay builds project modules into an empty temporary directory with warnings treated as errors. The gate compares each theorem with a separately stated Lean type and audits its transitive axioms. Each contract used only `propext`, `Classical.choice` and `Quot.sound`. The integer checks enumerate all 17,008 two-row derangements for n = 2 through 8 with the first row fixed, 48 larger lower-bound examples, the two block sums, 16 unpadded sizes and every padded size from 20 through 220.

The shifted-cap checker enumerates every admissible second-row cap on the same 17,008 small rectangles, tests all 30 rounding residues on larger rectangles, and includes a pointwise counterexample to omitting the penalty.

The paper builds from `../paper/` with LaTeX and BibTeX. The release PDF was produced with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1796083200`. Sources include the bibliography. [LaTeX](../paper/paper.tex) · [Bibliography](../paper/references.bib)
