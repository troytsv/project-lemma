# End-to-end proof dependencies

The [unconditional principal proof](Problem002.lean) derives the lower bound from all sixteen kernel-checked marked-layout exclusions. The independent sixteen-block witness gives equality. The ratio-family theorem specializes to 17 at scale one, 16 at scales two and four, and 15 at all other positive scales. The exact bipartite theorem has its own proof. [Statement and axiom audit](VERIFICATION.md) · [Structural audit](STRUCTURAL-AUDIT.md) · [Priority review](../solution/PRIORITY.md)

The [transverse pencil exclusion](PENCIL-TRANSVERSE.md) leaves six two-type, six three-type and four four-type layouts. Equivalently, the unrestricted feasibility question reduces to extensions of two explicit unmarked five-row systems. At most three doubled types meet any one block. The [five-type exclusion](FOUR-BOUND.md) bounds the total at four.

The [twenty-point sample reduction](TWENTY-SAMPLE.md) connects every surviving marking to a finite search on 11, 12 or 13 additional singleton masks. Lean checks 21 rejected candidates in the first four-double marking. The sixteen exclusions together discharge the unrestricted lower bound.

The [marked-five dependency map](MARKED-FIVE.md) covers the universal reduction to eight residual designs and the unconditional bound of seven doubled patterns. Older ranges below describe intermediate milestones.

## From arbitrary blocks to the structural reduction

| Input and exact implication | Verification and remaining work |
|---|---|
| An indexed family with capacities at most k is feasible iff an exactly-k indexed family exists, for k ≤ v. The exact minimum agrees with the minimum distinct-block count when feasible. | CoveringNumber proves padding, label transport, and the minimum characterization. The objective permits repeated blocks and repeated incidence rows. |
| Every point has rank r ≥ 4; its off-diagonal intersection excess is at most 11r−39. The number n of rank-four points is at least 20, and at least 60−2n have rank five if this lower bound is positive. | Incidence proves these directly from block capacities and coverage. Each low row has at most five excess units. Its multiplicity is at most two. |
| Two different doubled four-types intersect once. | DoubledLinear derives the residual cross-pair cover in the twice-intersecting case from the actual blocks. The nine-block obstruction has an independent proof; triple or larger intersections exhaust the available excess. CoreOrbit verifies the ordered pair normal form and its cell stabilizer. |
| Eleven pairwise linear four-types cannot all occur. Ten doubled types cannot occur. | ElevenCore proves the thirteen-coordinate count and the slot contradiction. TenPencil and TenCatalogue derive the pencil and ternary normalization from arbitrary labelled rows, exhaust the 70 normalized completions, check the relabelings, and apply the two verified PriceCertificate inequalities. The two representatives are also distinguishable by coordinate degrees: only the second has a coordinate of degree one. This proves at most nine doubled low types for any cover. No assumption of catalogue membership is in the applied theorem. |
| Some physical low point has a unique membership type. | LowSingleton combines the population ≥20, fibre cap two, and the verified bound of nine. TwentyExact doubles the twenty-point ground set with identifiable twins and proves C(20,6,2)=16 independently of the forty-point optimum. |
| Two or more doubled types cannot occur. | Lean excludes every one of the sixteen marked samples, and the conventional computation independently exhausts all sixteen. [Two-geometry reduction](PENCIL-TRANSVERSE.md) [Five-type exclusion](FOUR-BOUND.md) · [Exterior repeated types](PENCIL-WORD-BOUND.md) |
| Low types intersecting in three blocks form a matching on distinct types. Every full cover has a doubled type. | LowBlock proves the same-missing-anchor exception and full-low-block rigidity. ForkPressure prices the two forced residual rows and the nine ordinary rows, ruling out different missed anchors for every labelled fork. Combining matching with the frame bound excludes zero doubled types. Padding gives an equivalence to unrestricted feasibility. See the [counting proof and alternate-kernel replay](TRIPLE-MATCHING.md). |
| Once d≤1, the coordinate exchange graph is a forest, has at most five edges and m≤6 physical triple-intersection pairs. | Lean verifies disjoint type pairs, parallel edges, cycles of distinct supports and the physical charge for each pair of points. A balanced cycle would create a new full cover with two doubled types, contradicting the marked upper bound. This works for every full cover. [Formal exchange and charging proof](OriginalFrameFinal.lean) · [Original counting argument](../checkpoint4/EXCHANGES.md) |

## From incidences to the contradiction

For low points L and selected rank-five points H, IncidenceFrame proves the dot-product identity for centered membership vectors, the zero-sum restriction on fifteen coordinates, the weighted frame inequality on the actual ordered populations, and the diagonal terms. IncidenceBounds derives the three moment bounds from actual row budgets and chooses H using the population theorem.

Let Q=sum over ordered distinct low pairs of 2 for an intersection of size three and 6 for an intersection of size four. The original weight 13/70 gives Q>36 for every admissible fifteen-block cover, including the low-only argument above 23. There is no structural bound or unproved premise on the population in this Lean theorem. In the conventional proof Q=4m+12d, hence m≤6 and d≤1 give Q≤36. The selected end-to-end proof uses a stronger population bound and a separate verified sample argument. The exchange proof now independently supplies the structural upper bound to the original weighted contradiction. The stronger mean bound Q>2n, also derived from the covering, allows a separate route by proving Q≤2n. Subtracting the selected mixed excess from the high-row budget makes weight 1/5 sufficient. An injective collection of low types in which each point has at most one triple partner would violate this inequality. The verified triple-partner matching now converts every fork into a duplicate. The later projected-frame argument excludes one doubled type. The marked reductions leave only two, three and four doubled types.

## Constructions, exact minima and family

Witness checks a sixteen-block cover; the independent replay tests all 780 distinct point pairs. RatioFamily imports the verified fourteen-block lower bound from Problem 001. Exact scale one follows by replication counting and a seventeen-triple witness. At three and all scales at least five, actual common-support multiplicities give the matching fifteen-block upper bound. The historical scale-two equality now follows independently via LowSingleton. Theorem all_scales_except_four quantifies these values together. The statements ratio_four_exact_iff and ratio_classification_iff reduce both conclusions to the unrestricted exclusion, now proved in Problem002. Passing one of these equivalences as a purported proof of the unconditional theorem fails the publication gate.

BipartiteExact covers arbitrary cross pairs on disjoint sides of sizes 16n and 20n at capacity 12n. It proves the universal lower bound nine, the necessary block sizes and unique cross-pair coverage at nine, divisibility by three, the two product-grid constructions and the exact minimum. It has no dependency on the marked-layout enumeration.

## An alternative certification route

The [four-graph reduction](FOUR-GRAPHS.md) now proves that fifteen-block feasibility is equivalent to at least one of four fixed residual graphs admitting an eleven-block cover. Each full-graph refutation remains outstanding. The independent specification encodes edge membership by bitwise intersection. The proof computes the graphs by coordinate and point relabelings of actual covers.

CoverCNF proves both directions of a general finite SAT encoding. NumberedCNF proves that its numeric variable numbering is injective and relates the exported formula to the unrestricted mathematical problem. The forty-point instance has 165,180 clauses, 347,100 literal occurrences and 19,500 appearing variables. Its DIMACS header has upper variable index 31,760 because the numbering reserves unused witnesses. SHA-256 of the emitted LF file is `e721a5e551cec762764169d3ee2e629ffd737a5130c43324bd877938fe0ed1dd`. To emit it, use the pinned Lean environment with the compiled dependencies on LEAN_PATH and run `lean --run NumberedCNF.lean 40 12 15 target.cnf` from a copy of the source module.

KernelLRAT and LRATPilot check CaDiCaL proof steps on two small covers by kernel reduction using the pinned standard library's LRAT soundness theorem. The (2,1,1) control uses the identical general encoding and a checked equality to its six-clause specialization; the (3,2,2) control uses a nine-clause pair encoding independently aligned over all 64 ordered block choices. Dropping the terminal conflict is rejected. A parsed integer-action array is untrusted data. The module imports checker implementations for kernel reduction; taking a compiled Boolean on trust introduces an extra axiom and fails the publication rule. [Lean reference on proof validation](https://lean-lang.org/doc/reference/latest/Validating-Proofs/)

A 15-second single-process CaDiCaL 2.1.2 pilot on the unsplit forty-point formula exhausted its wall-clock budget and returned no certificate. A complete LRAT certificate would have supplied an alternative to the structural argument. The bounded control proves the architecture works at small scale and supplies no runtime estimate for the large case. A useful next comparison is a certified structural split on a normalized doubled pair versus the unsplit encoding, measuring proof bytes and kernel-checking time on a solved branch before attempting global coverage. A direct translation of the largest JavaScript search visits tens of millions of nodes per marked case; its success message is not a kernel certificate.

## Rank-five multiplicities

At this stage of the argument, every full cover has at least two and at most nine distinct doubled rank-four types. Lean first forces the one-double branch to have twenty rank-four points and Q ≤ 52. Then `twenty_bonus_gt_52` rules out those inequalities for every physical cover, using kernel-checked certificates over all 192 rank-five partitions. The subsequent five-type exclusion lowers the upper bound to four. [Rank-five dependencies and evidence](RANK-FIVE.md)

## Reproduction and readiness

The committed workflow has separate jobs for the manuscript, conventional replay, and the mandatory Lean gate. The gate checks the exact independent statement and transitive axioms, allowing only propext, Classical.choice and Quot.sound. The dated v1.0.0 archive is a historical record. The current local archive includes its own copy of the upstream Problem 001 Lean sources and pin files. Compiled Mathlib dependencies can be obtained using the instructions in [VERIFICATION.md](VERIFICATION.md). The local formal rebuild uses a fresh output directory; the full 42-contract gate, independent kernel checks and conventional replay have separate receipts. External publication and registration require authorization. The independent PublicationSpec is preparation for a future Comparator challenge; it assigns no external verification or review status.
## Twenty-point color-tree dependencies

The fixed physical copies and singleton codes in [TwentySampleNumericDomain.lean](TwentySampleNumericDomain.lean)
give the exact domain for each marked layout. The hereditary charge and
triple checks feed [TwentySampleColorTransfer.lean](TwentySampleColorTransfer.lean).
Each certificate rules out the specified cardinality by a coloring and a
complete split on exceptional rows. The optional per-query rejection hints
are checked by [TwentySampleHintTransfer.lean](TwentySampleHintTransfer.lean).
The three accepted representative exclusions feed the triad argument and
then [TwentySampleFirstMarking.lean](TwentySampleFirstMarking.lean), which
removes the first four-double marking. All other geometry and family
dependencies appear in the preceding table.

The [orbit verification record](ORBIT-VERIFICATION.md) follows the same
physical reduction through the other marked cases. It identifies the archived
inputs, the Lean obligations and the completed kernel checks.
