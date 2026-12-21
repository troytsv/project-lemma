# Verification record for Problem 032

## Version 1.0.0 · 21 December 2026

**Troy Valiyaparampil.** [Sharp Degree Bounds for Nut Graphs of Order 17n with Two Vertex Orbits and Three Edge Orbits](paper/paper.pdf). Project Lemma 032, preprint. [Citation](CITATION.cff) · [Reproduction guide](checks/README.md) · [Prior work](PRIORITY.md)

Theorem 2 classifies compatible partitions into seventeen cells at odd cofactors at least three and gives the sharp degree criterion for prime cofactors greater than 17. Theorem 3 applies without the partition at prime cofactors above an explicit function of the degree bound. The paper does not claim unrestricted nonexistence at any of the exceptional primes. At 167, the graph without a cell system is from [Paper 029](https://github.com/troytsv/project-lemma/releases/tag/nut-graph-orders-v1.0.0).

## Statements and dependencies

[Statement.lean](Statement.lean) gives the propositions. The [inventory](formal/theorem-contracts.json) names the proof declarations for all 38 comparisons. The first four spell out the physical objects, including the neighbour equations over the reals, the two equivalence relations defined by the full graph automorphism group, the partition when required and the neighbourhood sizes when bounded.

| Manuscript claim or supporting step | Proof file | Statement IDs |
| --- | --- | --- |
| Theorem 2, both directions and the uniform construction bound | [Physical](formal/NutOrderPhysical.lean) | `equal-cells`, `cell-cap`, `least-cell-degree` |
| Theorem 3, arbitrary actions at bounded degree and the uniform criterion | [Seventeen](formal/NutOrderSeventeen.lean) | `arbitrary-actions`, `uniform-optimum`, `fixed-cap` |
| Sharpness for each finite value, necessity, and Example 4 | [Physical](formal/NutOrderPhysical.lean) | `all-four`, `necessity-on-bad-primes`, `examples`, `order-2839` |
| Infinite exceptions at each fixed bound | [Seventeen](formal/NutOrderSeventeen.lean) | `bad-primes` |
| Sections 2.1–2.3, construction bounds | [Seventeen](formal/NutOrderSeventeen.lean) | `odd-composite`, `four-steps`, `steps-3`, `steps-5`, `steps-7`, `steps-13`, `order-51` |
| Lemma 5, sum over a nonempty set of nonzero residues | [AffineCase](formal/NutOrderAffineCase.lean) | `prime-sum` |
| Section 2.2, restriction on nonconstant frequencies | [Orientation](formal/NutOrderOrientation.lean) | `mixed-symbol` |
| Section 2.3, the 51-vertex board | [Three](formal/NutOrderThree.lean) | `array-witness` |
| Lemmas 7–8 and the two label relations | [PrimeCells](formal/NutOrderPrimeCells.lean) | `prime-circulants`, `internal-rows` |
| Lemma 9 and the divisibility obstruction (7) | [Cells](formal/NutOrderCells.lean) | `label-tests`, `split-test` |
| Section 4.1, the forced split and its degree | [Recovery](formal/NutOrderRecovery.lean) | `cell-split` |
| Section 4.2, projection to the cycle and final arithmetic | [Seventeen](formal/NutOrderSeventeen.lean) | `cycle-projection`, `cell-degree-check` |
| Theorem 10, connected graphs and the given automorphism | [AffineCase](formal/NutOrderAffineCase.lean) | `connected-chart` |
| Corollary 11, regular graphs at a product of odd primes | [PrimeOrder](formal/NutOrderPrimeOrder.lean) | `regular-exclusion` |
| Lemma 13, normalizing permutations on at most sixteen letters | [FibreActions](formal/NutOrderFibreActions.lean) | `small-orbits` |
| Lemma 12, motion of both specified ends and the actual partition | [AffineCase](formal/NutOrderAffineCase.lean) | `ordered-recovery`, `prescribed-cycles` |
| Corollary 14 and the degree bound given an affine action | [AffineCase](formal/NutOrderAffineCase.lean) | `affine-split`, `affine-degree` |
| Lemma 15 and Section 7, slope arithmetic | [Moves](formal/NutOrderMoves.lean) | `slope-order`, `slope-alternatives`, `slope-degree-check` |

The proof of the full result also uses the following supporting files.

- [Boards](formal/NutOrderBoards.lean) gives the graph definitions and the coordinate presentation. [Products](formal/NutOrderProducts.lean) supplies the odd products, the four-step graph and label actions. [Orientation](formal/NutOrderOrientation.lean) contains the two-part construction and its kernel argument.
- [Coordinates](formal/NutOrderCoordinates.lean) establishes the simultaneous shift and sets up the harmonic functions. [HarmonicChart](formal/NutOrderHarmonicChart.lean) proves the polynomial and moment arguments. [PrimeOrder](formal/NutOrderPrimeOrder.lean) passes to products of primes.
- [FibreActions](formal/NutOrderFibreActions.lean) analyzes stabilizers on a level. [Recovery](formal/NutOrderRecovery.lean) gives the short null vector and combines the class actions. [AffineCase](formal/NutOrderAffineCase.lean) states the results on the specified graph and permutation.

## Release checks

Candidate under verification. The [archive verifier](checks/audit_exact_archive.py) checks the published inputs against a Git commit and can compare those inputs with the Lean receipt. The [independent graph tests](checks/verify.py) and [two-reader check](paper/readback.py) are separate from the proof replay.

OpenAI Codex performed the mathematical and rendered-page self-review, including reviews by helpers in the same model family. This preprint has not undergone independent human peer review. See [Contributions, p. 16](paper/paper.pdf#page=16), [AI disclosure](../../AI_DISCLOSURE.md) and [licensing](../../LICENSING.md).
