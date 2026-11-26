# Six doubled types excluded

For every full fifteen-block covering of forty points, Lean proves that at most five distinct rank-four types occur twice. Its proof includes every labeling of the physical blocks and points. The upper bound of six for capacity-at-most-twelve blocks remains a separate theorem. Padding preserves pair coverage and may change the number of doubled types.

| Normalized six-core | Physical obstruction | Evidence |
|---|---|---|
| 1 | 493 packing nodes. At 15 terminal low populations, twelve admit no rank-five mask, two leave a low row's excess unpaid, and one cannot fill a block. | [Complete exclusion](SixFirst.lean) |
| 2 | 1,153 packing nodes. Two terminal populations admit no rank-five mask and two leave excess unpaid. | [Complete exclusion](SixSecond.lean) |
| 3 | 61 nodes. In the sole terminal population, all eligible rank-five masks use block 11. It would need twenty high points, with only four remaining places. | [Complete exclusion](SixThird.lean) |
| 4 | 515 graded nodes. Seventeen price leaves handle up to sixteen underpriced singleton types each, checking all admissible deficit combinations. The other 241 leaves use the unmodified price inequality. | [Complete exclusion](GradedSixFour.lean) |

The [combined theorem](SixBound.lean) transports all six pairs using catalogue completeness. The first three arguments track the complete set of singleton low rows through every symmetry split. The rank-five boundary applies only after all twenty low points have been accounted for. The [model](SixPackingModel.lean), [program soundness](SixPackingProgram.lean), and [boundary witnesses](SixPackingLeaf.lean) express these requirements independently of the Python search. The deletion-of-avoidance control and conventional counts are in [the probe record](../checkpoint3/six_boundary_probe.md).

For cases one and two the branch batches and boundary checks used 224.08 and 316.72 process CPU seconds. Building the fourth-case generated module took 1,427.39 wall seconds. These measurements have different units and exclude proof development. The pinned primary kernel accepted the four physical exclusions and their combined theorem with warnings treated as errors. Each reported only `propext`, `Classical.choice`, and `Quot.sound`.

Recreate the checked search sources from the problem directory with `python -B checkpoint3/six_packing_tree.py 1`, the same command with `2`, `python -B checkpoint3/six_third_tree.py`, and `python -B checkpoint2/extension/lean_graded_six_four.py`. The physical root and conclusion modules are maintained in Lean. The full source rebuild and axiom policy are in [VERIFICATION.md](VERIFICATION.md).

## Two additional reusable obstructions

[LowTrade](LowTrade.lean) proves that replacing singleton donor rows by distinct previously singleton rank-four recipient rows preserves pair coverage. Equality of the per-column donor and recipient counts preserves every block size. If there are d old doubled types and k recipients, the new cover has at least d+k doubled types. The capacity-twelve upper bound thus gives d+k≤6. A full cover maximizing the doubled count has no nonempty trade of this kind. [Finite mask interface](TradeMasks.lean) · [Three physical search controls](TradeControls.lean)

The four-double positive control archived in checkpoint 4 contains a four-for-four trade. Its new cover would have at least eight doubled types. Each exact-five positive control contains a two-for-two trade. This explains three restricted-search witnesses independently of triple matching. The support-reduction mechanism has an established integer-cone antecedent, and Project Lemma used a related exchange in its earlier dissociation argument. Priority of this parameter-specific application remains uncertain. [Eisenbrand and Shmonin](https://infoscience.epfl.ch/bitstreams/57686095-3a21-4754-9525-80a75f08fe79/download) · [Earlier project argument](../checkpoint4/DISSOCIATION.md)

[LightPrefix](LightPrefix.lean) applies the two-column obstruction to any selected multiset of physical low rows. All selected points sharing the common triple contribute, including repeated types. This lets a certificate reject a partial population before assigning the higher-rank points. The primary covering-number claim remains provisional.
