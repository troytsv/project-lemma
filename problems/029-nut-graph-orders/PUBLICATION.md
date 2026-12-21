# Verification record for Problem 029

## Version 1.0.0 · 21 December 2026

**Troy Valiyaparampil.** [Nut Graphs with Two Vertex Orbits and Three Edge Orbits at 66 Prescribed Orders](paper/paper.pdf). Project Lemma 029, preprint. [Citation](CITATION.cff) · [Reproduction guide](checks/README.md) · [Prior work](PRIORITY.md)

Theorem 1 gives the 66 orders listed by Rozman and Šparl, with 29 particular witnesses outside their orbital construction. Theorem 2 gives the exact singularity test and all automorphisms under the stated label hypotheses. The earlier 15 orders and the 22 applications of the diagonal method have separate entries. The argument about the whole interval depends on the earlier authors’ computation. Neither that computation nor the entire nonprime-order conjecture is included in the formal conclusion.

## Statements and dependencies

The [statement file](Statement.lean) gives the full propositions. The [inventory](formal/theorem-contracts.json) identifies each by the stable ID below and supplies its Lean theorem name. The 53 comparisons include the original kernel and orbit predicates, the specialized constructions and intermediate statements used in the proof. They do not count 53 separate discoveries.

| Manuscript claim or supporting step | Proof file | Statement IDs |
| --- | --- | --- |
| Theorem 1, pp. 1–2, 14. Literal 66 and disjoint lists | [Conclusion](formal/Conclusion.lean) | `literal-table-five`, `exact-partition`, `remaining-orders`, `outside-product-layout` |
| Theorem 1. All 29 exclusions under relabelling | [Exclusion](formal/Exclusion.lean) | `orbital-necessary`, `beyond-orbital`, `target-nonpresentation` |
| Theorem 2, pp. 2–4. Actual edges, sizes, profile and divisor | [Physical](formal/Physical.lean) | `all-adjacencies`, `order-and-degrees`, `exact-profile`, `balanced-divisor` |
| Lemma 3, p. 4. Invariant blocks of equal size | [Physical](formal/Physical.lean) | `orbital-divisor` |
| Theorem 2. Real kernel and both directions of balance | [Kernel](formal/Kernel.lean) | `point-pair-kernel`, `kernel-balance-iff` |
| Theorem 2. Balance without degree separation | [Balanced](formal/Balanced.lean) | `balance-suffices`, `all-symmetries-from-balance` |
| Theorem 2. Signs and opposite neighbourhoods | [NoSwap](formal/NoSwap.lean) | `no-side-exchange` |
| Degree-separated versions used in examples | [Family](formal/Family.lean) | `point-pair` |
| Degree-separated rigidity | [Reconstruct](formal/Reconstruct.lean) | `point-pair-all-symmetries` |
| Divisor for a common grid | [Grid](formal/Grid.lean) | `common-grid-divisor` |
| Section 2, p. 5. The example on 2,839 vertices | [Target](formal/Target.lean) | `target-incidence`, `target-result`, `target-real-kernel`, `target-degrees` |
| Sections 2 and 2.1, pp. 5–6. Existence and unbounded odd cofactors | [Family](formal/Family.lean) | `order-2839`, `unbounded-odd` |
| Sections 2.1 and 4. Interval products and Table 2 | [Outside](formal/Outside.lean) | `interval-products`, `point-pair-catalogue` |
| Section 2.1. Product formula | [Conclusion](formal/Conclusion.lean) | `size-product` |
| Sections 2.1 and 3.3. Two binary families and labels | [Branches](formal/Branches.lean) | `two-binary-branches`, `binary-label` |
| Section 2.2. Equal halves, order 180 and the regular family | [Matched](formal/Matched.lean) | `same-halves`, `regular-180`, `regular-uniform` |
| Section 2.2. Four-point failure | [Boundary](formal/Boundary.lean) | `four-points-fail` |
| Section 3.1, p. 7. Binary lines | [GrassRows](formal/GrassRows.lean) | `disjoint-binary-lines` |
| Section 5, pp. 10–12. Equation (3) | [QuadLinear](formal/QuadLinear.lean) | `incidence-square`, `incidence-dual`, `incidence-intertwiner` |
| Section 5. Labelled geometry, family and order 86,683 | [QuadCase](formal/QuadCase.lean) | `flag-graph`, `quadrangle`, `quadrangle-family`, `order-86683` |
| Lemma 4, p. 13. Coupled blocks | [BundleMoves](formal/BundleMoves.lean) | `coupled-block-criterion` |
| Section 6, p. 13. Order 119,467 | [Bundle619](formal/Bundle619.lean) | `order-119467` |
| Section 7, pp. 13–14. Diagonal criterion | [DiagMoves](formal/DiagMoves.lean) | `diagonal-criterion` |
| Section 7. Cycle coefficients | [Conclusion](formal/Conclusion.lean) | `odd-cycles` |
| Section 7. The 22 assignments | [Corollaries](formal/Corollaries.lean) | `diagonal-cases` |
| Section 7. Earlier family and its 15 orders | [Problem006](formal/Problem006.lean) | `odd-cycle-family`, `fifteen-listed-orders` |
| Section 7. Earlier kernel calculation | [Spectrum](formal/Spectrum.lean) | `real-kernel` |
| Section 7. Earlier orbit counts | [Specification](formal/Specification.lean) | `vertex-orbits`, `edge-orbits` |

The proof starts from finite simple graphs. [Specification](formal/Specification.lean) defines a real adjacency kernel with a nowhere-zero spanning vector. The relations on vertices and unordered edges quantify over all automorphisms. For the literal list, the independently written proposition expands those definitions. [Target](formal/Target.lean) and [Physical](formal/Physical.lean) also connect each of the three graph rules directly to adjacency, so the physical construction can be checked without inferring it from counts.

The [orbital specification](formal/OrbitalPresentation.lean) quantifies over arbitrary transitive groups on the indices and both label sets, orbitals, and a bijection from the original vertices. It allows a nonsymmetric cross orbital. The requirement that the represented graph be simple excludes loops. [Exclusion](formal/Exclusion.lean) proves the implications for the grid and internal tensor layouts. The incidence witnesses fail the grid divisibility test. The coupled graph fails the tensor test.

For the finite geometry, [QuadData](formal/QuadData.lean) gives the incidence bits, permutations and descent data. [QuadMoves](formal/QuadMoves.lean) and [QuadCounts](formal/QuadCounts.lean) allow the proof to establish the orbit and incidence conditions from these values. The interpretation via field coordinates, the numerical examples and the comparison with the 35-vertex drawing are independently reproducible checks. The proof of existence does not assume that interpretation or import an asserted search result.

The [verification workflow](../../.github/workflows/nut-graph-orders.yml) separates the conventional calculations, manuscript build and clean Lean replay. It verifies the packaged files against the specified commit before building, matches the source digests to the proof audit and checks all expected propositions, including their axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

This preprint has not undergone independent human peer review. Page 15 records the human and AI contributions.
