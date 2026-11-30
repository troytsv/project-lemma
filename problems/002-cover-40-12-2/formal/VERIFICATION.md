# Reproduce the Lean verification

On 30 November 2026 the full local gate passed all 42 independently specified theorem contracts after compiling [the three unconditional principal declarations](Problem002.lean). Only `propext`, `Classical.choice` and `Quot.sound` occur in their transitive axiom sets. Every necessary marked layout has a kernel proof. The [certificate index](../checkpoint4/orbit-certificates/index.json) supplies the inputs for the generated proofs.

Use Lean 4.36.0 and the Mathlib revision pinned in the Problem 001 `formal/lake-manifest.json`. From `problems/001-mills-number-14/formal` in a clean checkout, run the following with Python 3.10 or newer. The first command installs the pinned upstream build artifacts. Lake verifies the project source build separately.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.LinearAlgebra.FiniteDimensional.Basic Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.Combinatorics.SetFamily.Shatter Mathlib.Combinatorics.SimpleGraph.Acyclic
lake --wfail build L14 Solution
lake env python3 -B ../../002-cover-40-12-2/formal/rebuild.py
```

Problem 002's runner discovers its Lean source modules, orders them by imports, and compiles them into a temporary directory with warnings treated as errors. It prints the SHA-256 of each staged module. It then checks the theorem names in `theorem-contracts.json` against the corresponding propositions in `PublicationSpec.lean`. The specification defines admissible pair covers, the conventional covering number, and cross-pair covers independently of the implementation. Its indexed families allow repeated blocks and repeated membership patterns. `PublicationAlignment.lean` checks that the three models are definitionally equal to the ones used in the proofs. The checker requires the exact proposition and audits transitive axioms of each theorem and contract. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.

Successful compilation of the source modules establishes the component results they state. The publication gate also requires unconditional declarations for the fifteen-block impossibility, exact covering number, and infinite family, the sixteen-block construction, and the exact scaled bipartite optimum. The gate exits nonzero while any required declaration remains missing or conditional.

## Manuscript and contract correspondence

The independent statement for the physical forest reduction is in [OriginalFrameSpec.lean](OriginalFrameSpec.lean). Compiling [OriginalFrameFinal.lean](OriginalFrameFinal.lean) also checks its proof dependencies, including the 13/70 inequality, and rejects dependence on the pre-existing unrestricted exclusion. The final inventory retains the earlier 39 claims and adds three. [Adversarial audit](FINAL-AUDIT.md) · [Resource and discovery feedback](RESEARCH-FEEDBACK.md)

| Manuscript claim | Independent proposition | Scope checked |
| --- | --- | --- |
| Theorem 1 and the fifteen-block reduction | `PublicationSpec.noFifteen` | Every indexed family of fifteen blocks on forty points, with capacity at most twelve and no restrictions on repeated blocks or membership patterns. |
| Marked upper bound | `PublicationSpec.fullAtMostOneDouble` | Starting with at least two doubled types in a full cover leads to an excluded marking. |
| Forest reduction | `PublicationSpec.originalFrameBounds` | At most six unordered physical triple-intersection pairs and one doubled type, 20–23 rank-four points, and ordered bonus at most 36. |
| Original weighted proof | `PublicationSpec.noFifteen` | A second declaration consumes the forest reduction and the strict weighted lower bound on the bonus. |
| Sixteen blocks suffice | `PublicationSpec.sixteenConstruction` | An actual indexed sixteen-block family covers all distinct point pairs and satisfies the capacities. |
| Theorem 1, exact forty-point value | `PublicationSpec.exactCoveringNumber` | The conventional exactly-sized block covering number is sixteen. |
| Theorem 1, full ratio family | `PublicationSpec.familyClassification` | Every positive integer scale, with both extremal directions implicit in each exact covering number. |
| The exact bipartite theorem | `PublicationSpec.scaledBipartite` | Every positive integer scale, both disjoint group sizes, additive block capacity and the exact minimum in both divisibility cases. |
| Nine-block bipartite rigidity | `PublicationSpec.nineBlockRigidity` | Divisibility and the two exact side sizes in every block of any feasible nine-block family. |
| Nine-block bipartite uniqueness of coverage | `PublicationSpec.nineBlockUnique` | Every cross pair belongs to exactly one indexed block. |
| Strict mean overlap bound | `PublicationSpec.meanBonus` | For every hypothetical fifteen-block cover, the ordered bonus sum (Q) strictly exceeds twice the number of rank-four points. |
| Duplicate-or-fork consequence | `PublicationSpec.duplicateOrFork` | Repeated rank-four membership types or a rank-four point with two distinct rank-four partners meeting it in three blocks. |
| Exact family values outside scale four | `PublicationSpec.scalesExceptFour` | Every positive scale except four, with the scale-two value and proof independent of the scale-four exclusion. |
| At most nine doubled rank-four types | `PublicationSpec.atMostNineDoubles` | Counts all distinct rank-four membership types shared by two distinct points. |
| A singleton rank-four type exists | `PublicationSpec.existsSingletonLow` | Every hypothetical fifteen-block cover has a rank-four point whose membership type occurs exactly once. |
| Triple-partner matching | `PublicationSpec.tripleMatching` | Two rank-four partners of the same rank-four point, each sharing three of its blocks, have identical rows in any full cover. |
| Reduction to a doubled witness | `PublicationSpec.doubledWitnessReduction` | Arbitrary fifteen-block feasibility is equivalent to existence of a full witness with a repeated rank-four row. |

From the Problem 002 directory, run `python3 -B solution/replay.py` for the independent conventional computation. It requires Node.js and runs separately from the Lean job. Its success provides independent computational evidence for the research argument. The publication gate requires the corresponding exclusions to follow within Lean.

The contracts `PublicationSpec.fourLayoutReduction`, `PublicationSpec.tenGroupHigh` and `PublicationSpec.fourResidualBounds` check the reduction to four fixed residual graphs, the ten-point group restriction, and both bounds for all four graphs. The [four-graph audit](FOUR-GRAPHS.md) gives export commands, point ordering and the scope of each check.

The independent `oneDoubleHighTriple` contract checks the twenty-point population and the existence of a rank-five type of multiplicity at least three in the one-double branch. The [rank-five checkpoint](RANK-FIVE.md) records the proof, numerical evidence and remaining links.

The contracts `PublicationSpec.twentyBonusGt52` and `PublicationSpec.twoDoubledTypes` verify the conclusion of the entire 192-profile exclusion and its consequence for every full covering. [Proof chain and certificate replay](RANK-FIVE.md)

## Exported proof recheck

In a Lean 4.36.0 environment where `LEAN_PATH` resolves the compiled `BipartiteExact` module and its imports, recheck the exact bipartite result as follows.

```sh
leanexport BipartiteExact -- CoverForty.scaled_bipartite_exact > scaled-bipartite.ndjson
leanchecker --from-export scaled-bipartite.ndjson
leanchecker-paranoid --from-export scaled-bipartite.ndjson
lean4lean --import scaled-bipartite.ndjson
```

The local Windows recheck exported 53,648,440 bytes in 4.4 seconds. The standard and paranoid Lean kernels accepted the export in 4.2 and 5.3 seconds, respectively. The bundled independent Lean4Lean kernel checked 12,487 declarations in 4.8 seconds. All three read the same proof export and depend on its correspondence to the named source declaration. The separate publication contract checks the statement against `PublicationSpec.scaledBipartite` and enforces the transitive axiom allowlist. The recheck covers the scaled bipartite theorem and its dependencies.

A second export combined `CoverForty.TenCatalogue.doubled_types_le_nine` and `CoverForty.all_scales_except_four`. It produced 106,993,987 bytes in 7.0 seconds (SHA-256 `08c84cf9aa7296d4e2c9d054a99a1561e890eb90ded2661a23d845fb8da71b25`). Lean4Lean reached the 90-second cutoff without a verdict. Both declarations passed the pinned primary Lean kernel and independent statement/axiom checks. The separate alternate-kernel acceptance above applies to the scaled bipartite result.
