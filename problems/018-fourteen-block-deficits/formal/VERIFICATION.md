# Formal verification

The package uses Lean 4.36.0 and the mathlib commit pinned in the [Lake manifest](lake-manifest.json). From this directory, run

```sh
lake exe cache get Mathlib.Tactic Mathlib.Basic.Real.Basic \
  Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.LinearAlgebra.FiniteDimensional.Basic \
  Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sigma \
  Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Card Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Topology.Order.Compact \
  Mathlib.Topology.Instances.Real.Lemmas
lake env python3 -B replay.py
```

Replay builds the local import closure of [Mills018.lean](Mills018.lean) and [Transition](Mills018/Completion/Transition.lean) into an empty directory with warnings treated as errors. It checks the vendored source hashes and rejects proof placeholders, added axioms, unsafe declarations, and native decision shortcuts in the local closure. The CI job also verifies the checked-out commit and matches each upstream dependency checkout against the Lake manifest.

## Version 5 and the exact transition

The [53 contracts](theorem-contracts.json) retain all 28 earlier specifications. The [referee statements](../Statement.lean) reproduce them and the 25 additions in Lean. The maximum uses at most fourteen blocks of size at most $k$. For the minimum the number of blocks varies and each has size exactly $k$. Blocks are indexed and may coincide. The [clean replay](replay.py) checks definitional equality, the transitive axioms of the theorems and expected propositions, every compiled module and the link to the referee statements. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Eleven deliberately altered contracts must fail, including a closed lower endpoint, a change to the first order and removal of the cutoff at seven in favor of six.

| Claim in the paper | Contract | Main proof |
| --- | --- | --- |
| Theorem 1, maximum from seven | cutoff | [Physical27](Mills018/Completion/Physical27.lean) |
| Theorem 1, exact 14 or 15 over the interval | transition | [Transition](Mills018/Completion/Transition.lean) |
| First order requiring fifteen for $k\ge13$ | first-fifteen | [Transition](Mills018/Completion/Transition.lean) |
| Least threshold six assuming the two covering numbers | historical | [Historical](Mills018/Completion/Historical.lean) |
| Lemma 2, modular price for patterns meeting all Barker rows | price-residual | [Price](Mills018/Price.lean) |
| Theorem 3, positive real support at mass 1320 and load bound 405 | real-copy | [Physical27](Mills018/Completion/Physical27.lean) |

[Tight27](Mills018/Completion/Tight27.lean) keeps a subfamily of the original positive patterns. [Base27](Mills018/Completion/Base27.lean) sets up the incidence bounds. The cases use [Light27](Mills018/Completion/Light27.lean), [Two27](Mills018/Completion/Two27.lean), [Ranks27](Mills018/Completion/Ranks27.lean) and the ten-pattern argument in [TenLinear](Mills018/Completion/TenLinear.lean), [Weighted27](Mills018/Completion/Weighted27.lean), [TenPairs](Mills018/Completion/TenPairs.lean) and [TenWeight27](Mills018/Completion/TenWeight27.lean). The copy gives a restriction on the original integer counts, allowing the earlier price and attainment lemmas to close the formula. The [common construction](Mills018/Completion/Band27.lean) falls one short at capacities 16 and 25. Transition checks both separate covers against their original physical specifications. The two cited small covering numbers at capacities five and six are hypotheses only in the claim about the least threshold.

From the problem directory run the five standalone checks with Python 3.11 or newer.

~~~sh
python3 -B checks/verify.py
python3 -B checks/threshold.py
python3 -B checks/sharper.py
python3 -B checks/capacity111.py
python3 -B checks/transition.py
~~~

The [last check](../checks/transition.py) reads the printed tables and reconstructs the labelled blocks. It also groups the [archived covers](../checks/fifteen-blocks.json) on 53 and 83 points and compares the masks and multiplicities with the Lean data. It shares design inputs with the formal proof. The additional 81-point cover illustrates the limit of the interval. The data are credited to Jan de Heer and Steve Muir in [Gordon's La Jolla Coverings Repository v1.2.1](https://doi.org/10.5281/zenodo.24119701), CC BY 4.0. The original block labels are unchanged.

## Earlier results retained in the replay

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

## Capacity 111 in version 4

The new contracts verify the minimum number of size-111 blocks on 364 labelled points, impossibility for at most fourteen blocks of capacity 111, the cutoff 91 and the thirteen remaining tests. The upper construction uses the twenty placement lists of Problem 002. An independent checker expands the actual blocks and checks every pair. The new negative control changes the minimum to fourteen. [Ten four-edges](Mills018/Threshold/Ten.lean) · [Physical conclusions](Mills018/Threshold/Capacity111.lean) · [Upper construction](Mills018/Threshold/Fifteen.lean)
