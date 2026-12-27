# Sums with three or four prescribed shifts

The inputs are finite subsets of an additive abelian group. Inside each set the equation `x+z=y+y` forces `x=y=z`, including the case `x=z`. The ambient group can be infinite. The output cardinality counts distinct sums. Multiplicities count ordered pairs from the original Cartesian product.

## Reading the proof

[Statement.lean](../Statement.lean) states the main contracts as propositions. Each comment names the proof in this directory. The following starting points lead into the arguments.

| Question | Entry points |
| --- | --- |
| Three shifts, the integer case, incidence components and simultaneous choices | [AbelianClaims](AbelianClaims.lean), [AbelianBound](AbelianBound.lean), [AbelianWitness](AbelianWitness.lean) |
| Equality for four shifts, construction and separation | [FourClaims](FourClaims.lean), [FourEquality](FourEquality.lean), [FourFibres](FourFibres.lean), [FourTrap](FourTrap.lean) |
| Excess, shapes, costs of deletion and the stronger five-shift estimate | [StableClaims](StableClaims.lean), [StablePlane](StablePlane.lean), [StableFibreKeep](StableFibreKeep.lean), [StableFive](StableFive.lean) |
| Greatest equality subset, stability and sharp examples | [JointClaims](JointClaims.lean), [JointStability](JointStability.lean), [JointSharp](JointSharp.lean) |
| Unique sums, recognition, simultaneous deletion and recovery | [RecClaims](RecClaims.lean), [RecMain](RecMain.lean), [RecPass](RecPass.lean), [RecRecover](RecRecover.lean), [RecSharp](RecSharp.lean) |

In the last row the singleton criterion uses exactly four shifts. Recovery for at least four shifts first tests for a square with independent order-three axes. Only then does it keep rows whose original sums all have multiplicity greater than one. On any other input with at least four shifts the function returns the empty set. The proof of greatestness assumes both progression conditions. The examples do not establish optimality of the constants 5 and 20 in the sufficient conditions.

## Reader commands

Run from this directory in the complete source tree. Use unoptimized Python 3.10 or later and the standard library. On Windows use `py -3` or a 64-bit Python executable in place of `python3`. These two commands do not invoke Lean.

```sh
python3 -I -B -X utf8 replay.py --sources
python3 -I -B -X utf8 replay.py --cache-modules
```

For verification, use Lean 4.36.0 at the commit in [lean_tools.py](lean_tools.py), the nine detached revisions in [lake-manifest.json](lake-manifest.json) and their upstream objects. The package root normally is `.lake/packages`. With an existing Lake installation the cache targets above can be supplied to `lake exe cache get` after preparing the pinned packages. Use a clean extraction. For offline use, pass the absolute path of the installed compiler to avoid toolchain lookup through a version manager. The driver clears ambient Lean, Lake and Elan settings and uses the supplied packages without updating them. A system with a shared cache can pass `--packages PATH` and `--lean PATH` on each of the following commands. Only use a compatible, trusted cache. Revision checks do not authenticate the upstream objects.

```sh
python3 -I -B -X utf8 replay.py --preflight
python3 -I -B -X utf8 replay.py --imports ../import-test
python3 -I -B -X utf8 replay.py --output ../proof-run
```

The preflight checks the compiler, revisions and direct upstream objects. The optional import test rebuilds the Hall module from pinned upstream source and loads the combined external imports with Lean. The full replay repeats that test before compiling the proof modules. Use a new destination outside this directory and the package cache, with an existing parent. Preserve the file bytes, including the line-ending exceptions in [.gitattributes](.gitattributes).

The driver builds serially with one Lean thread, ignores ambient project library paths and keeps every new object in the destination. It checks imported object digests and the complete object list. The upstream Hall artifacts stay outside the project library. A successful full run writes `verified.json` last, with object and log hashes. A preflight, an import test and a source check each leave the theorem verification outstanding.

## Coverage

* All 95 source modules are in the import closure of the statement sheet. The referee checks the 67 declarations from [theorem-contracts.json](theorem-contracts.json) against both the raw inventory and the sheet. The folding check compares every rendered proposition to its unwrapped expression by reflexivity.
* The uniform results have direct checks at arbitrary universe level, in addition to the level-zero entry points used by the standard checker. There are 46 level checks and 44 further exact declarations in the [coset](checks/fibres/spec.json) and [deletion](checks/deletion/spec.json) inventories, 35 of those with `Type*`. Expected propositions in these inventories use the level parameters of the target. See [probes.py](probes.py).
* The module audit counts all 1,425 declaration entries. The nine dependency checks preserve 1,423 distinct names, including three separate occurrences of the generated equation for `AbelianFour.square`. Each occurrence is retained in its own module. Only `propext`, `Classical.choice` and `Quot.sound` are allowed as axioms. The [integer comparison](checks/triple/IntegerInterface.lean.in) uses the predicate and type directly and imports no earlier integer proof.
* The driver requires 339 original changed statements to fail in their prescribed places and rejects swapping the two five-shift claims. It also tests finite-ambient substitutions. These are checks of the statement comparison. They do not establish the mathematical negations of the altered statements.
* The scripts under [boards](boards/) compute directly on finite inputs. [Evaluate](checks/recognition/Evaluate.lean.in) and [four further contrasts](boards.py) compare the compiled functions with literal rows and outputs. The eight-shift test has no singleton sums, but it requires the empty output because the shifts do not form a square. These executable tests are separate from the kernel proofs.
