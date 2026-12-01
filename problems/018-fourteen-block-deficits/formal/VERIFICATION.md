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
