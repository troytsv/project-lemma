# Verification record for Problem 031

## Version 1.0.0 · 21 December 2026

**Troy Valiyaparampil.** [The Maximum Order of a Pair Covering with Fifteen Blocks](paper/paper.pdf). Project Lemma 031, preprint. [Citation](CITATION.cff) · [Reproduction guide](checks/README.md) · [Prior work](PRIORITY.md)

Fifteen blocks of capacity 26 cover all pairs of 86 points. Covering 87 requires sixteen blocks. Capacity 26 is the only exception at or above two to the formula of [Paper 022](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.4). This paper establishes the first capacity from which that formula always holds and resolves the remaining small orders.

| Paper | [Exact statements](Statement.lean) and proof |
| --- | --- |
| Theorem 1, pp. 1–6 | [`from_thirteen` and `least_start`](formal/Spectrum78.lean) hold without any small-case assumptions. |
| Corollary 2, pp. 1–6 | [`complete`](formal/Spectrum78.lean) uses the two earlier exclusions [identified here](checks/README.md#the-two-earlier-exclusions). They cover capacities 3, 6, 7 and 12. The other capacities are included in `spectrum`. |
| Theorem 3, pp. 1–6 | [`minimum57` and `minimum87`](formal/Minimum78.lean) use distinct, exact-size blocks. [`shifted57` and `shifted87`](formal/TransferOne78.lean) prescribe each of fifteen sizes. |
| Theorem 4, pp. 2, 6–16 | [`shape`](formal/Shape78.lean) works on arbitrary real weights after zero entries are dropped. All weights on the given family must be nonnegative, and the positive types must intersect. |
| Theorem 6, p. 7 | [`exact_grid`](formal/ExactGrid78.lean) gives compatibility and [`nine_forced`](formal/Threshold78.lean) gives strict occurrence. The [equality example](formal/Endpoint78.lean) and [family below equality](formal/Below78.lean) show both thresholds are sharp. |
| Lemma 7, p. 8 | [`degree_bound`](formal/Price78.lean) and [`border_witness`](formal/Sharp78.lean) separate the strict degree bound from its endpoint. |

The statements are in the namespace `Stars15.Small`. The [verification workflow](../../.github/workflows/fifteen-block-maxima.yml) checks the examples, PDF and manuscript, compares the source archive with the commit, and builds the Lean proof from the archive. The proof derives the necessary inequalities from the original sets. The [independent elimination](checks/quints.py) reproduces the counts of Table 5. The counts are not premises of the proof.

This preprint has not undergone independent human peer review. Page 17 identifies the data sources and contributions.
