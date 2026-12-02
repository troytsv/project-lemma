# Formal verification

The package uses Lean 4.36.0 and the mathlib commit pinned in the [Lake manifest](lake-manifest.json). From this directory, run

```sh
lake exe cache get Mathlib.Tactic Mathlib.Basic.Real.Basic \
  Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.LinearAlgebra.FiniteDimensional.Basic \
  Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sigma \
  Mathlib.Data.Finset.Card Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Topology.Order.Compact \
  Mathlib.Topology.Instances.Real.Lemmas
lake env python3 -B replay.py
```

Replay builds the local import closure of [Mills018.lean](Mills018.lean) into an empty directory with warnings treated as errors. It checks the vendored source hashes and rejects proof placeholders, added axioms, unsafe declarations, and native decision shortcuts in the local closure. The CI job also verifies the checked-out commit and matches each upstream dependency checkout against the Lake manifest.

The [literal theorem contracts](theorem-contracts.json) specify the eventual maximum and seed attainment directly in terms of labelled finite sets and blocks. They expand the entire period-21 formula. The other contracts specify the eventual Barker-copy theorem and the modular pricing inequality. The shared publication gate checks the exact type and the transitive axiom allowlist for each theorem and each contract. Replay also requires the gate to reject the eventual-maximum contract when it substitutes residue 20 for residue 19.

[Cover](Mills018/Cover.lean) relates physical covers to intersecting incidence types and their integer multiplicities. [Stability](Mills018/Stability.lean) uses the maximum of a continuous mass function on a compact set, together with the finiteness of the support space, to obtain a common cutoff. [Price](Mills018/Price.lean) proves the sharper modular obstruction for types meeting every Barker row. [Seeds](Mills018/Seeds.lean) proves attainment for every capacity at least 21 by extending one of 21 checked seeds. [Main](Mills018/Main.lean) combines these results.

The [vendoring manifest](Verification/mills017-provenance.json) records SHA-256 digests of the Git blobs copied from [Problem 017 v1.0.0](https://github.com/troytsv/project-lemma/tree/2e49b028995e1320c2dafc2c3180f4e995cd7eeb/problems/017-mills-14-extremizers/formal). These 20 files are precisely the local transitive source closure of `Mills017.Classification` and `Mills017.BarkerChecks`. Four of the files originated in Problem 001, and the [upstream provenance manifest](https://github.com/troytsv/project-lemma/blob/2e49b028995e1320c2dafc2c3180f4e995cd7eeb/problems/017-mills-14-extremizers/formal/Verification/l14-provenance.json) records their port history.

## Effective cutoff and finite reduction in version 2

The cap-6300, mass-20688 inequalities force the sparse positive subfamily to have eleven four-edges and three five-edges. Reweighting its incidence profile gives an exact optimizer and invokes the checked 017 uniqueness theorem. The [physical bridge](Mills018/Threshold/Physical.lean) expresses the original point covering by multiplicities, reduces to a subfamily, and retains inclusion in the original support for applying its modular price. The [cutoff](Mills018/Threshold/Maximum.lean) covers every physical order including equality at the ratio boundary. The [small seeds](Mills018/Threshold/SmallSeeds.lean) and [replication proof](Mills018/Threshold/Small.lean) give attainment from six and reduce all possible later failures to the [literal list of 48 capacities](Mills018/Threshold/Tests.lean).

The acceptance suite checks thirteen claims in total. The additional cutoff control changes 364 to 363 in the independently stated type. Rejection checks that the contract encodes the stated bound. Feasibility at 363 remains a separate mathematical question. The capacity-six equivalence explicitly carries the nineteen-point exclusion. The values at five and six used in the manuscript's least-threshold conclusion are credited to published results.

The [threshold checker](../checks/threshold.py) independently evaluates the arithmetic endpoints, validates the progressions and replication, and checks 38 labelled coverings. It shares the published seed table, two archived coverings and the point-cover check with the other verification.

## Sharper physical threshold in version 3

The physical density test now uses mass 14,052 and cap 4,284. The sparse certificate counts the incidence demands of all fourteen vertices, including those lying on a possible light third five-edge. A separate packing count rules out twelve four-edges. The earlier eventual and effective covering statements remain in the exact-type inventory. Eight further contracts check the copy in the given incidence family, the stronger physical result, its integral consequence, the bound from 112, the literal set and size of the reduced test list, and both finite equivalences. The negative controls change 112 to 111 and replace the listed capacity 111 by 110, alongside the two previous controls. The earlier proof with the original normalization is available at the [version 2 tag](https://github.com/troytsv/project-lemma/tree/fourteen-block-deficits-v2.0.0/problems/018-fourteen-block-deficits/formal).

[New physical contracts](Mills018/Threshold/Sharper.lean) · [Independent arithmetic and controls](../checks/sharper.py)

## Capacity 111

The new contracts verify the minimum number of size-111 blocks on 364 labelled points, impossibility for at most fourteen blocks of capacity 111, the cutoff 91 and the thirteen remaining tests. The upper construction uses the twenty placement lists of Problem 002. An independent checker expands the actual blocks and checks every pair. The new negative control changes the minimum to fourteen. [Ten four-edges](Mills018/Threshold/Ten.lean) · [Physical conclusions](Mills018/Threshold/Capacity111.lean) · [Upper construction](Mills018/Threshold/Fifteen.lean)
