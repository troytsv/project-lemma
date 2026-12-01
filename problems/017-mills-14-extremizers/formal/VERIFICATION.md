# Formal verification

The release uses Lean 4.36.0 and the mathlib commit pinned by [the Lake manifest](lake-manifest.json). From this directory run

```sh
lake exe cache get Mathlib.Tactic Mathlib.Basic.Real.Basic \
  Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.LinearAlgebra.FiniteDimensional.Basic \
  Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Prod Mathlib.Data.Finset.Card \
  Mathlib.Algebra.BigOperators.Ring.Finset
lake env python3 -B replay.py
```

CI checks out the pinned source revision and verifies the Git revision of each cached dependency checkout against the manifest. Replay builds the local import closure of [Mills017.lean](Mills017.lean) into an empty directory with warnings treated as errors. It checks the vendored sources against their content hashes and rejects proof placeholders, local axioms, unsafe definitions and native decision shortcuts on the local import path.

The [literal contracts](theorem-contracts.json) independently check that `Mills017.barker_unique` classifies every intersecting support of distinct subsets of fourteen vertices with positive real weights, unit capacities and total mass 23/7. Its conclusion requires a single vertex permutation carrying both the support and the weights to Barker's construction. The shared gate checks the declaration's exact type and the transitive axioms of both declaration and contract. Replay also checks that changing the mass to 22/7 causes a type rejection. Three further contracts cover probability normalization at load 7/23, the integer multiplicity classification, and attainment by every positive integer replication. The last two give both directions of the integer classification. They are proved in [Consequences](Mills017/Consequences.lean).

[Classification](Mills017/Classification.lean) applies the published support reduction and the [rank exclusions](Mills017/Eliminate.lean). The [petal](Mills017/Petals.lean) and [placement](Mills017/Place.lean) arguments recover the split projective plane and a single vertex permutation. The [reconstruction](Mills017/Reconstruct.lean) identifies the nine words after independent symbol relabellings. [BarkerChecks](Mills017/BarkerChecks.lean) gives the strict dual edge charges and an exact integer inverse of the incidence matrix after scaling by 63. [Extension](Mills017/Extension.lean) uses the dual equality to determine the full support and weights. This final step applies to arbitrary finite supports containing the reconstructed Barker support.

The four [vendored modules](L14) are the minimal Problem 001 source closure. They are byte-for-byte copies of the published 4.36 port at commit `8d0a3d7a91ebdad7fb835798059c8da1120df553`. The [provenance manifest](Verification/l14-provenance.json) records those content hashes and the hashes of the corresponding Lean 4.24 files at `mills-14-v1.0.0`, commit `13b6ca12d0ae6bdfe3de0f6d3c78b5ee0756a1d5`. The port adds module visibility and updates renamed library and tactic identifiers.

From the problem directory run `python3 -B checks/check_barker.py` for the independent Barker data, all-mask charge enumeration, order-three reconstruction and negative controls. This check does not use Lean or its compiled proof objects.
