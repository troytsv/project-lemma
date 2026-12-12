# Verification of the fifteen-block results

The [referee statements](../Statement.lean) spell out the quantified propositions. The [contract inventory](theorem-contracts.json) supplies the expected types. This directory contains all local proof dependencies.

| Claim | Where to start |
|---|---|
| Upper bound and divisibility for integer covers | [Result15](Result15.lean) |
| Fractional maximum, positive support, incidence partition and margins | [Sharp15](Sharp15.lean) |
| Theorem 2 in coordinates, including all zero entries | [Necessary22](Necessary22.lean), [Transport22](Transport22.lean), [Converse22](Converse22.lean) |
| At most nine four-element types on the original positive support | [Applications47, four_types](Applications47.lean), [Transfer47, lift](Transfer47.lean), [OriginalRule47](OriginalRule47.lean) |
| Reduced support and exact maximum from capacity 27 | [Finish47](Finish47.lean), [Build15](Build15.lean) |
| Fourteen through sixteen blocks and the common-centre stars | [Applications47](Applications47.lean) |

Theorem 3 needs no bound on the number of original types. The load is summed only over types containing the specified label. The intersection condition also applies to each type paired with itself, which excludes the empty type. The separate sparse theorem assumes at most fifteen types and tight loads if exactly fifteen remain.

The formal argument at eleven four-element types uses [the fractional ceiling](Bounds47.lean) from an earlier step in the proof. Appendix B gives a separate counting proof. The arbitrary-graph asymptotic and data-limit interpretation rely on cited results.

## Reproduce

From the problem directory, use Python 3.11 or later for the examples. For the proof use Lean 4.36.0 and the nine dependency revisions in [the manifest](lake-manifest.json). From an extracted repository archive, run

```sh
python3 -B checks/physical.py
cd formal
lake exe cache get Mathlib.Tactic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Basic.Real.Basic Mathlib.Data.Finset.Card Mathlib.Data.Finset.Powerset Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sigma Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.LinearAlgebra.FiniteDimensional.Basic Mathlib.Topology.Instances.Real.Lemmas Mathlib.Topology.Order.Compact
lake env python3 -B replay.py --jobs 2
```

With a matching cache already present, the download step can be skipped. The [workflow](../../../.github/workflows/fifteen-block-coverings.yml) checks dependency revisions after fetching them. A single compiler is the default. Each uses one thread and a 4,000 MiB memory limit. For retained logs, pass `--output` with a new directory outside the proof tree.

The [driver](replay.py) builds the 148 modules reachable from the two roots in a fresh output directory. It checks the 55 inherited files against [the 018 v5 inventory](provenance.json). These come from the [fourteen-block result](https://github.com/troytsv/project-lemma/tree/4a8fc64e5a10a3cab368c5544b9fed0290aaa6f5/problems/018-fourteen-block-deficits/formal), including its 001 and 017 dependencies. The interval here uses only the unconditional part of 018.

The repository checks all 26 expected types, the linked statement definitions and the transitive axioms of every local declaration. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Each of [43 altered types](changed-types.json) must fail at its own comparison. For example, replacing strict positivity by nonnegativity in Theorem 3 changes the specified type. These comparisons check statement fidelity. They do not assert that every altered proposition is false.

Theorem 2 uses nonnegative real weights. The positive support drops zero entries. Extend the original weights by zero outside the input family before relabelling. The permutation acts on all fifteen labels, including the three absent from every four-set. The weight identity holds on all 32,768 subsets. The [grid checker](../checks/grid.py) reconstructs the permutation and array from three examples with scrambled labels and tests both the surviving types and the weight identity.

The Python examples check actual pairs, capacity constraints, the printed construction rows and a small star colouring. They share construction data with the formalization. The universal bounds come from the proofs.
