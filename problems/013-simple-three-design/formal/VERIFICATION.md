# Formal verification

## Five-set multiplicity in v7.0.0

`Design16.PentadPilot.pentad_multiplicity_le_two` takes a finite set of seven-point subsets of sixteen points. It assumes that every triple occurs exactly five times, and concludes that at most two blocks can contain any specified five-set. The proof includes the reduction to seven columns, the two restrictions on the unmarked rows, and all five possible degree profiles. It imports the earlier unconditional intersection bound. The changed-statement control requests an upper bound of one.

The release inventory contains 138 Lean modules, 58 independently specified theorem types and 14 altered-statement controls. All 57 previous contracts are retained. A separate Python check constructs all 1,188 sorted exterior layouts and uses integer square counts to reject each one. Run `python3 -I -B checks/pentad.py` from the numbered problem directory. The Lean theorem uses the analytical five-profile proof. [Physical proof](PentadCap.lean) · [Independent checker](../checks/pentad.py)

## Universal block intersections in v6.0.0

`Design16.FourthOrder.block_intersection_le_five` assumes only distinct seven-point blocks on `Fin 16` and five blocks on each triple. It proves that any two distinct blocks in the family meet in at most five points. The second contract, `Design16.FourthOrder.deleting_three_points_injective`, shows that restricting the blocks by deleting any set of at most three points preserves their distinctness. The altered-statement controls change the intersection bound to four and the allowed deletion size to four.

`NoSix.lean` applies the repeated-six and saturated-five restrictions, classifies the endpoint rows using `SixProfiles.lean`, and excludes them using point and pair moments and the eight-point exterior counts. The layer arithmetic is also checked without Lean by running `python3 -I -B checks/six_profiles.py` from the problem directory. The main proof and deletion corollary use the physical block family throughout. The exact types are in [theorem-contracts.json](theorem-contracts.json). The v5 inventory and controls are retained.

## The unbalanced rational witness in v5.0.0

The replay covers 118 Lean modules, 55 literal contracts and eleven altered-statement controls. It includes all 54 v4 contracts and their ten controls.

The new contract, `Design16.Unbalanced.physical_unbalanced_witness`, gives distinct seven-point blocks on sixteen points with positive rational weights at most one. Every triple has total weight five. The 35 blocks through point 15 all have weight one, and exactly three contain the ordinary triple `{0, 2, 8}` in the checked witness. The contract states that at least three marked blocks contain some ordinary triple. Its altered statement changes the required total weight from five to six.

The finite checks cover every increasing triple. The proof connects those checks to the rational incidence sum over the physical family of finite sets. The [exact witness data](../checks/unbalanced/positive-13.json) are also available separately.

## The balanced derived family in v4.0.0

The replay covers 111 Lean modules, 54 literal contracts and ten altered-statement controls. All v3 contracts and controls are included. Starting from physical incidence counts, the kernel proves the seven-pentagon decomposition and reconstructs the given blocks from fifteen distinct words of mutual Lee distance nine. Separate contracts check the action of the order-seven permutation on the explicit model from Polak’s equation (8.13). New negative controls change five pentagon vertices to six, the code distance from nine to eight, and the period of the point permutation from seven to six. The code uniqueness theorem and Eslami’s extension exclusion are literature inputs to the final application.

The independent Python check follows labelled blocks around a cycle and tests its signed certificate with integer arithmetic. It also checks a rational completion of the six-block prefix. [Independent check and controls](../checks/balanced/README.md)


Lean 4.36.0 and the upstream Git revisions pinned in [lake-manifest.json](lake-manifest.json) reproduce the proof. From this folder run:

```sh
lake exe cache get $(python3 -B replay.py --upstream-imports)
lake env python3 -B replay.py
```

The replay builds the proof modules from their sources into an empty temporary directory, with warnings treated as errors. It matches the physical theorems against independently stated [exact contracts](theorem-contracts.json), checks the transitive axioms of both sides, and checks that [altered statements](negative-controls.json) are rejected. Its only allowed axioms are `Classical.choice`, `propext`, and `Quot.sound`. Computational proof steps reduce in the Lean kernel.

The v2.0.0 replay covers 83 modules, 45 literal theorem contracts and four
altered-statement controls. The 36 v1 contracts and their three controls
are included in those totals.

## Useful cuts and the adjacent profile in v3.0.0

The v3.0.0 replay covers 96 modules, 49 literal theorem contracts and seven
altered-statement controls. It retains the full v2 inventory and its four
controls. Three new controls change 735 cuts to 736, 400 ordered exchanges to
401, and nine unmarked-layer quints to ten.

| Exact proposition | Lean declaration |
| --- | --- |
| At least 735 unordered useful bisections | `Design16.GoodCuts.many` |
| Two distinct useful bisections are related by a single exchange | `Design16.GoodCuts.adjacent` |
| At least 400 ordered pairs of useful bisections are related by a single exchange | `Design16.GoodCuts.adjacent_density` |
| The specified nine-point projection cannot occur | `Design16.AdjacentObstruction.physical_profile_impossible` |

Use `python3 -B checks/useful_cuts.py` from the problem directory to
reproduce the cut constants without Lean. The checker enumerates all
oriented eight-point sides and verifies its physical index-ten control
on all 560 triples using the explicit host masks in `formal/HalvingHostChee.lean`.

## Physical incidence additions in v2.0.0

| Exact proposition | Lean declaration |
| --- | --- |
| Every four-set belongs to at most four blocks | `Design16.FourthOrder.four_set_bound` |
| Every five-set belongs to at most three blocks | `Design16.FourthOrder.five_set_count_le_three` |
| Among the three blocks through a five-set, the points outside that five-set are pairwise disjoint | `Design16.FourthOrder.saturated_five_disjoint_extras` |
| If a six-set belongs to two blocks then no block meets that six-set in exactly five points | `Design16.FourthOrder.doubled_six_no_five_overlap` |
| For a quartet with four containing blocks, four outside points cannot each belong to exactly two of those blocks | `Design16.FourthOrder.no_four_double_quartet` |
| Each block shares six points with at most one other block | `Design16.SixMatching.physical_degree_le_one` |
| At least 80 unordered point pairs are clean | `Design16.SixMatching.physical_eighty_good_roots` |
| The quartet residual identity for a pair of distinct outside points | `Design16.FourthOrder.quartet_residual_off_diagonal` |
| The quartet residual identity for a single outside point | `Design16.FourthOrder.quartet_residual_diagonal` |

A clean pair `{a,b}` has no disjoint six-set `S` for which both
`S ∪ {a}` and `S ∪ {b}` are blocks. The altered statement raises 80
to 81, which the exact type gate rejects.

These proofs start from the complete triple-incidence condition on
the original block family. `QuartetCap` uses the lower incidences
counted in `FourthOrder`. `DoubleOmissions` combines `RootLedger`,
`OddIntersections`, and `ForbiddenShell`. `SixMatching` applies
`SaturatedFive` and counts the pairs with a six-set witness.
`QuartetResidual` counts rooted incidences using `Bisection16`.

## Independent affine host checks

From the problem directory run both independent incidence checks:

```sh
python3 -B checks/verify.py
python3 -B checks/affine.py
```

The first regenerates the block orbits and checks the 560 actual triples, the 10,153 distinct orbit pairs, parity certificates, and relabellings. The second uses the published starter blocks and the five pairs in the paper to reconstruct the smaller parity certificate and independently produce the twelve isomorphic host designs.
