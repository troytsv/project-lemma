# Reproducing the six-point theorem

The objects in the main theorem are finite sets of integers. The hypotheses are cardinality six and the absence of a nontrivial three-term arithmetic progression. The reflection set is the image of all ordered pairs under $(a,b)\mapsto 2a-b$. An affine image uses a nonzero signed multiplier. The equality contract includes the four literal sets and quantifies over integer translations and multipliers.

| Proof step | Lean source | What the step establishes |
| --- | --- | --- |
| Physical definitions, casts and witnesses | [ReflectionCore.lean](ReflectionCore.lean) | Reflection commutes with affine maps. Each listed integer set has six elements, is progression-free and gives 26 reflections. A rational image of a listed shape in the integers has integral parameters. |
| Delete one point | [Deletion.lean](Deletion.lean) | Every six-point rational candidate of size at most 26 has a five-point deletion of size at most 21, counting reflection values in each case. |
| Five-point classification | [FiveCatalogue.lean](FiveCatalogue.lean) | Positive rational gaps yield collision equations. The finite projection checks force three independent rows, whose minors determine a listed shape. |
| Coverage and catalogue details | [FiveChecked.lean](FiveChecked.lean) · [FiveStatistics.lean](FiveStatistics.lean) | The row catalogue covers every permitted collision. Each of the 144 bases is a distinct increasing primitive list and is checked on its actual coordinates. |
| One-coordinate extension | [Extension.lean](Extension.lean) · [SixExtension.lean](SixExtension.lean) | At most 26 physical values force a crossing of unequal slopes, and six times the crossing parameter is integral. The transfer returns the classification to the original rational set. |
| All crossing cases | [CollisionMass.lean](CollisionMass.lean) · [SixCatalogue.lean](SixCatalogue.lean) · [IntLineCheck.lean](IntLineCheck.lean) | A loss of at least $L-26$ values among $L$ distinct functions requires at least that many coincident pairs. Twelve segments cover the catalogue. The checker tests the remaining integer samples on their physical sets. |
| Uniqueness and final statements | [Inequivalence.lean](Inequivalence.lean) · [Reflection019.lean](Reflection019.lean) | The four classes are inequivalent over the rationals. The integer bound, equality equivalence and unique representative hold without a diameter bound. |

## Pinned Lean replay

The package uses Lean 4.36.0 and mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The manifest records every dependency. From this directory, run the following commands with the pinned Lean and Lake on your path.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Data.Int.Basic Mathlib.Data.Finset.Sort
python -B replay.py
```

The runner checks the dependency revisions and builds every local module into a fresh directory with warnings treated as errors. It checks the [theorem inventory](theorem-contracts.json) against the resulting declarations, allowing only propositional extensionality, classical choice and quotient soundness. It also runs altered specifications and requires the expected type failures. The finite certificates are reduced by the Lean kernel. The independent scripts supply no proof axiom.

The referee replay also checks each declaration in all 32 compiled proof modules for the permitted axioms and compares the reader-facing statement sheet with the theorem contracts. The hosted verification attaches the module and statement audit as a downloadable receipt.

## Independent computations

From the problem directory run each check using Python 3 and Node.js.

```sh
python -B checks/five_extension.py
node checks/exterior-search.js
python -B checks/independent_classification.py
```

The first program constructs the five-point bases by exterior products and tests off-diagonal crossings. The second works directly in the five gaps of a six-point set. The third independently eliminates rows by integer arithmetic, rebuilds the five-point bases and includes the diagonal functions in its crossing test. It also checks bounded searches, fractional sixth points, large negative dilations and translations. All three recover the same four classes. The diameter bounds in the direct test apply only to those test inputs.

[Independent verification details](../solution/INDEPENDENT.md) · [Literature comparison](../solution/PRIORITY.md) · [Release record](../PUBLICATION.md)
