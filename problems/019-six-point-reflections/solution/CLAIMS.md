# Claims and proof locations

The [referee statement](../Statement.lean) renders the [exact contracts](../formal/theorem-contracts.json). The `Edition019` import covers the integer result, prime-field classification, and uniform deletion result. Scores throughout are cardinalities of the image of the full ordered product under \((a,b)\mapsto 2a-b\), including diagonal pairs. The progression-free hypothesis says that \(a+c=2b\) implies \(a=b\), which also gives \(c=b\).

## Integer result retained from version 1

| Claim | Stable contract IDs | Proof |
| --- | --- | --- |
| Every admissible six-set of integers scores at least 26. Equality has exactly one of the four displayed primitive representatives, allowing integer translation and either sign of nonzero integer scale. | `six-reflection-lower`, `six-reflection-equality`, `six-reflection-unique` | [Reflection019](../formal/Reflection019.lean) |
| Each representative is admissible and scores 26. The four are distinct under integer and rational affine changes. | `extremal-shape-physical`, `extremal-shapes-distinct-int`, `extremal-shapes-distinct-rat` | [ReflectionCore](../formal/ReflectionCore.lean), [Inequivalence](../formal/Inequivalence.lean) |
| At score at most 26 a rational six-set has a deletion scoring at most 21. A qualifying rational five-set is affine to a catalogue row. | `deletion-coverage`, `five-point-rigidity` | [Deletion](../formal/Deletion.lean), [FiveCatalogue](../formal/FiveCatalogue.lean) |
| The 144 catalogue lists are distinct, increasing and primitive, start at zero, and have diameter at most 24, attained by a listed example. The scores 19, 20 and 21 occur 2, 28 and 114 times. | `five-catalogue-size-and-distinctness`, `five-catalogue-members`, `five-catalogue-diameter-attainment`, `five-catalogue-reflection-counts` | [FiveStatistics](../formal/FiveStatistics.lean) |
| The sixth point is covered by a crossing of unequal slopes. The collision multiplicity bound justifies pruning the integer crossings. | `sixth-point-physical-coverage`, `collision-multiplicity` | [Extension](../formal/Extension.lean), [CollisionMass](../formal/CollisionMass.lean) |

## All prime fields

| Claim | Stable contract IDs | Proof |
| --- | --- | --- |
| Admissible six-sets exist exactly from prime 19. The minimum at each prime is both a lower bound and attained, with the explicit piecewise values in the manuscript. | `prime-admissible-existence`, `prime-minimum-physical`, `prime-minimum-from-53` | [PrimeReflections](../formal/PrimeReflections.lean), [LiteralAudit](../formal/LiteralAudit.lean) |
| Every minimizing six-set matches a unique listed affine type. The table is `Classification019.winners`, with finite coordinates in the catalogue and four stable rows. The separate finite claims check all 46 printed representatives, attainment, list distinctness and class counts. | `prime-minimizers-all-orbits`, `prime-exceptional-entries`, `prime-exception-class-counts`, `prime-printed-representatives` | [Edition019](../formal/Edition019.lean), [PrimeReflections](../formal/PrimeReflections.lean), [CompleteProof](../formal/CompleteProof.lean), [Reps019](../formal/Reps019.lean), [LiteralAudit](../formal/LiteralAudit.lean) |
| From prime 71, precisely the four literal shapes minimize. Among primes at least 29 the four reductions are affine-inequivalent. Their stabilizers are the identity alone for the first, and the identity and midpoint reflection for each of the other three. | `prime-four-classes-from-71`, `prime-four-shape-inequivalence`, `prime-four-shape-stabilizers` | [LiteralAudit](../formal/LiteralAudit.lean), [Orbits019](../formal/Orbits019.lean) |
| There are \(5p(p-1)/2\) actual minimizing subsets for primes at least 71, giving 12,425 at 71. This count ranges over sets of labelled field points. | `prime-minimizer-count`, `prime-minimizer-count-at-71` | [LiteralAudit](../formal/LiteralAudit.lean), [Count019](../formal/Count019.lean) |
| The eventual score and shape statements hold on all primes \(p\ge q\) exactly when \(q>47\) and \(q>67\), respectively. Restricted to prime cutoffs, the thresholds are 53 and 71. The witnesses at 47 and 67 have scores 25 and 26, with the latter outside the four stable types. | `prime-score-cutoff`, `prime-shape-cutoff`, `prime-cutoffs-exact-on-primes`, `prime-last-lower-counterexample`, `prime-last-extra-orbit` | [PrimeReflections](../formal/PrimeReflections.lean), [Endpoints](../formal/Endpoints.lean) |
| The two normalized charts give a progression-free integer model of diameter at most 27 for each qualifying five-set at \(p>27\). The score agrees for \(p>81\), where the five-point catalogue gives exactly the qualifying shapes and the score is at least 19. | `prime-five-point-model`, `prime-five-point-catalogue`, `prime-five-point-floor` | [Models](../formal/Models.lean), [CatalogueResult](../formal/CatalogueResult.lean), [BaseFloor](../formal/BaseFloor.lean) |
| The sixth point lies at an unequal-slope crossing. The signed multiplier has magnitude at most three and is nonzero in the field. At \(p>81\) the resulting six-point integer model has diameter at most 72 and the reduced model has the original field score. For \(p>216\) the integer score agrees as well. | `prime-sixth-point-root`, `prime-sixth-point-integral-lift`, `prime-six-point-model`, `prime-six-point-no-wrap` | [CatalogueCross](../formal/CatalogueCross.lean), [CrossingLift](../formal/CrossingLift.lean), [Transfer](../formal/Transfer.lean) |

The 72 catalogue representatives used in each large finite scan are scan rows. The contract makes no claim that all 72 are different modular orbits. The stable mass formula above does not assert any of the independently computed orbit masses for primes below 71.

## Uniform sharp deletion

| Claim | Stable contract IDs | Proof |
| --- | --- | --- |
| Over the integers and over every prime field, an admissible six-set scoring at most 27 has an actual point deletion scoring at most 21. | `sharp-deletion-integers`, `sharp-deletion-prime-fields` | [SharpDeletion](../formal/SharpDeletion.lean) |
| Uniformly across prime fields, the largest input bound at output 21 is 27. The smallest output bound at input 27 is 21. The literal witnesses appear at primes 43 and 37, respectively, with their original deletion counts. | `sharp-deletion-input-cutoff`, `sharp-deletion-output-cutoff`, `sharp-deletion-no-stronger-bounds`, `sharp-deletion-witnesses` | [SharpDeletion](../formal/SharpDeletion.lean), [ExactContract](../formal/ExactContract.lean), [DSharp](../formal/DSharp.lean) |

The sharpness claims concern a bound uniform over primes. The claims do not address sharpness over the integers, optimal deletion bounds at individual primes, or classification at score 27.
