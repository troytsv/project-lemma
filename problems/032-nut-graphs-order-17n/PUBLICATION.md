# Verification record for Problem 032

## Version 1.0.1 · 28 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/nut-graphs-order-17n-v1.0.1/nut-graphs-order-17n-v1.0.1.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/nut-graphs-order-17n-v1.0.1/nut-graphs-order-17n-v1.0.1-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/nut-graphs-order-17n-v1.0.0)

Each reference to a table now opens above its caption and data. In [Figure 1](paper/paper.pdf#page=5), the edge from 0 to 6 in the right panel now passes below the ring around 5. The other two edges still end at 3 and 5. The [PDF check](paper/readback.py) tests the table destinations and the gaps in the drawing. All six tables, theorem statements, proof sources and graph constructions retain their mathematical content.

Gemini Neon reviewed version 1.0.0. The verification and delivery records below refer to that edition.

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

The [proof workflow](https://github.com/troytsv/project-lemma/blob/8a49632481335685a95948568a1c5914ffa797fd/.github/workflows/nut-graphs-order-17n.yml) [passed all three jobs](https://github.com/troytsv/project-lemma/actions/runs/50898535321/attempts/1) at [`8a4963248133`](https://github.com/troytsv/project-lemma/commit/8a49632481335685a95948568a1c5914ffa797fd). The separate statement inventories on [main](https://github.com/troytsv/project-lemma/actions/runs/50898633665/attempts/1) and [the release tag](https://github.com/troytsv/project-lemma/actions/runs/50899465138/attempts/1) also passed.

- The [graph checks](https://github.com/troytsv/project-lemma/actions/runs/50898535321/job/157112729194) reconstructed ten graphs. At $p=239$ the 4,063 vertices have degrees 16 and 24, the vertex orbits have sizes 717 and 3,346, and the adjacency matrix has rank 4,062 modulo 479. The [independent tests](checks/verify.py) also reconstruct the example at 2,839 from Paper 029.
- The [manuscript build](https://github.com/troytsv/project-lemma/actions/runs/50898535321/job/157112928926) checked the paper with XeLaTeX and BibTeX. The [two-reader check](paper/readback.py) compared the normalized text of all 17 pages and checked the theorem samples, examples, six tables, links and six drawn edges of Figure 1. It rejected 16 incorrect readings and one incorrect drawing rule.
- The [Lean 4.36.0 replay](https://github.com/troytsv/project-lemma/actions/runs/50898535321/job/157113872222) built all 15 modules from the extracted source archive. It audited 1,828 kernel declarations, confirmed all 38 exact statement types and rejected all 38 changed types at the intended comparisons. The permitted axioms were `Classical.choice`, `Quot.sound` and `propext`.

An [earlier run](https://github.com/troytsv/project-lemma/actions/runs/50897233207/job/157109348332) stopped when the Lean interpreter hit its Linux memory limit on the eighth module. The [one-line change](https://github.com/troytsv/project-lemma/commit/8a49632481335685a95948568a1c5914ffa797fd) raises the Linux limit. The proofs, contracts and manuscript are unchanged. The successful run used the new archive from the start.

[Release](https://github.com/troytsv/project-lemma/releases/tag/nut-graphs-order-17n-v1.0.0) · [Paper](https://github.com/troytsv/project-lemma/releases/download/nut-graphs-order-17n-v1.0.0/nut-graphs-order-17n-v1.0.0.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/nut-graphs-order-17n-v1.0.0/nut-graphs-order-17n-v1.0.0-sources.zip) · [Checksums](https://github.com/troytsv/project-lemma/releases/download/nut-graphs-order-17n-v1.0.0/SHA256SUMS.txt) · [Delivery record](../../editions/receipts/032-nut-graphs-order-17n/v1.0.0.github.release/outcome.json)

All three anonymous downloads matched the verified draft and hosted build. The [archive verifier](checks/audit_exact_archive.py) matched all 186 members to the tagged commit and the proof receipt to the source ZIP.

| File | SHA-256 |
| --- | --- |
| Paper | `50141f3a81336d8305e2d330205b3d724cd8d71c513d6701507299d06636e6d6` |
| Source archive | `bf61b3f2922549e28d463252715aa6609299324e953444b525c92b37e680e936` |
| Checksum manifest | `cb3ea883cbbccdf373d30ae8617c0c4d0c142159db6124a9b02b1a47b679c3f6` |

OpenAI Codex performed the mathematical and rendered-page self-review, including reviews by helpers in the same model family. This preprint has not undergone independent human peer review. See [Contributions, p. 16](paper/paper.pdf#page=16), [AI disclosure](../../AI_DISCLOSURE.md) and [licensing](../../LICENSING.md).
