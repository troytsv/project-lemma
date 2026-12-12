# Verifying the prime-field and deletion theorems

[Edition019.lean](Edition019.lean) imports the integer, prime-field and uniform deletion proofs. The [claim map](../solution/CLAIMS.md), [reader-facing statements](../Statement.lean) and [machine inventory](theorem-contracts.json) specify 44 assertions. The 14 earlier integer contracts are retained. [Crossing.lean](Crossing.lean) and [Uniform/Crossing.lean](Uniform/Crossing.lean) serve different proofs and have distinct module names.

## Complete source replay

Use Python 3.10 or newer, Git and Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [manifest](lake-manifest.json) pins nine packages including mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Start with the complete source archive. The default Lake target is the earlier integer library. Run the following from this formal directory for the complete proof. Provision dependencies with the first command only if needed.

```sh
lake exe cache get
python -B replay.py --preflight
python -B replay.py --out /new/path/for-proof-objects
```

For an offline run supply `--lean /path/to/lean --packages /path/to/.lake/packages` on both Python commands. Use a trusted cache of upstream libraries built from clean checkouts. The preflight checks exact revisions and direct imports. It cannot authenticate the cache binaries. The output directory must be new. Omitting `--out` uses temporary storage.

The runner checks [source digests](proof-inputs.json), the full import closure and the statement inventory. It builds all 166 local modules from source with one compiler and warnings as errors. It checks the 41 original prime and deletion axiom reports and compares the 44 exact theorem types with their independently specified propositions. The referee audit visits every kernel declaration in every local module and checks the linked statement file. It allows only propositional extensionality, classical choice and quotient soundness. Negative tests cover the eight earlier altered integer contracts, an altered printed coordinate, three prime-field changes and four deletion changes. A type rejection tests the specification. Mathematical sharpness comes from the proof and its actual sets.

- [PhysicalDeletion](PhysicalDeletion.lean) and [Models](Models.lean) lead to a short five-point catalogue. [CrossingLift](CrossingLift.lean), [Transfer](Transfer.lean) and [IntegerResult](IntegerResult.lean) return a six-point set to the integers at primes above 216.
- [PrimeSmall](PrimeSmall.lean) handles primes through 23. [Verified](Verified.lean) checks all 38 primes from 29 through 216. [PrimeReflections](PrimeReflections.lean) joins the ranges and [LiteralAudit](LiteralAudit.lean) restates physical claims. [Edition019](Edition019.lean) compares all 46 printed representatives with the list used by the proof.
- [Score27](Score27.lean) analyzes the limiting deletion count. [UniformPath](UniformPath.lean) and [NormalizePath](NormalizePath.lean) lead to five forms. [SharpDeletion](SharpDeletion.lean) and [ExactContract](ExactContract.lean) conclude the integer and uniform prime-field implications and verify the modular sharpness examples.

## Earlier integer proof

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

## Independent checks

From the problem directory use Python 3.10 or newer with assertions enabled and Node.js 24. These numerical checks operate offline with no third-party Python or Node packages.

```sh
python -B checks/five_extension.py
node checks/exterior-search.js
python -B checks/independent_classification.py
python -B checks/prime/run.py
python -B checks/deletion/run.py
```

The first program constructs the five-point bases by exterior products and tests off-diagonal crossings. The second works directly in the five gaps of a six-point set. The third independently eliminates rows by integer arithmetic, rebuilds the five-point bases and includes the diagonal functions in its crossing test. It also checks bounded searches, fractional sixth points, large negative dilations and translations. All three recover the same four classes. The diameter bounds in the direct test apply only to those test inputs.

The [prime check](../checks/prime/README.md) compares the exceptional representatives, regenerates the finite certificates and independently enumerates through 241. The [deletion checks](../checks/deletion/README.md) test the five forms, literal endpoint witnesses and altered data. Finite comparisons are separate from Lean's proofs of universal coverage. [Typesetting and PDF checks](../paper/BUILD.md) give the distinct manuscript build.

[Independent verification details](../solution/INDEPENDENT.md) · [Literature comparison](../solution/PRIORITY.md) · [Release record](../PUBLICATION.md)
