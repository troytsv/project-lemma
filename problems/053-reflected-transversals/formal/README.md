# Checking the reflected weights argument

Start with [Statement.lean](../Statement.lean). The first proposition, `total-six`, asks for a subset of the given finite vertex set $V$. Every vertex of $V$ must have a neighbor in that subset, even if the vertex is itself selected. Both the degree hypothesis and the conclusion use only neighbors in $V$.

For the hypergraph statement `six`, keep the vertex set $V$ and replace the graph by a finite set of edge labels and a function assigning a set to each label. The hypothesis counts only vertices of $V$ in that set. Distinct labels may have equal sets. The conclusion gives an actual hitting set and a bound on its size.

## From the paper to the proof

Each identifier below selects one [statement](theorem-contracts.json). The [bindings](bindings.json) name its original declaration and the expression used to test a change. [Paper053](Paper053.lean) supplies 14 specializations to small universes for the shared statement reader. The checks also inspect the original types at their full universes.

| Paper | Identifiers | Argument |
| --- | --- | --- |
| Theorem 1 and the width-five case | `six`, `five` | [ReflectedHit](ReflectedHit.lean) passes from incidence rows to indexed edges and clears the denominators. |
| Corollary 2 | `total-bound`, `total-five`, `total-six` | [ReflectedUse](ReflectedUse.lean) takes the open neighborhoods as edges. Equal neighborhoods keep their vertex labels. |
| Theorem 3 | `transversal`, `indexed`, `capped` | [ReflectedHit](ReflectedHit.lean) and [ReflectedJoin](ReflectedJoin.lean) trim edges, select vertices of high degree and apply the bounded-degree argument. |
| Section 2 | `gap`, `improve`, `best`, `balanced`, `crosses` | [ReflectedCompare](ReflectedCompare.lean) compares the coefficients at all integer indices from four onward. In `crosses` the two sides are scaled by six. |
| Coefficients in (1)–(4) and (7) | `small`, `normalized`, `gain-pos`, `vertex-pos`, `edge-pos`, `step`, `drop`, `pays` | [ReflectedRates](ReflectedRates.lean) proves the sign and payment inequalities. The index in the file is $d$, so minimum edge size six uses $d=5$. |
| Lemma 4 | `weigh` | [RoundReflect](RoundReflect.lean) represents each variable column by two nonnegative weights with fixed sum. Swapping the two sides implements reflection. The lemma permits independent positive $d$ and $h$. |
| Equations (5)–(7) | `incidence`, `residual` | [ReflectedPack](ReflectedPack.lean) counts incidences and extracts disjoint columns. A column removed from consideration can still contribute to the residual fractional cover. |
| Section 5 | `fifteen`, `threshold` | [ReflectedBoundary](ReflectedBoundary.lean) supplies the graph on fifteen vertices, its four-vertex set, the failed triples and the six-vertex threshold test. |
| Covering designs | `cover-bound`, `cover-six`, `cover60` | [ReflectedUse](ReflectedUse.lean) hits the block complements. The numerical result is a lower bound, with no construction assumed. |

The 79 sources through [LineProof](LineProof.lean) come from [Paper 042](https://github.com/troytsv/project-lemma/releases/tag/affine-cover-inequalities-v1.0.0). They include the proof of the affine estimate used in Section 4. The replay rebuilds these sources locally. See [credits](../CREDITS.md) for the upstream modules.

## Clean replay

Use Python 3.11 or newer with assertions enabled, [Lean 4.36.0](lean-toolchain) at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and the [nine pinned libraries](lake-manifest.json), including Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Keep the paths through `problems/053-reflected-transversals` and the repository's `tools/skills/project-lemma-publication/scripts`. The shared referee and license belong to the source tree. The verifier checks their digests. Keep working paths short and avoid the platform's path-list separator.

In the repository root of the source tree, the following commands check the inputs and obtain the cache for the 19 direct Mathlib imports and their dependencies. The cache step needs access to the upstream packages. Once the cache is populated, the proof checks run locally.

~~~sh
set -eu
cd problems/053-reflected-transversals/formal
work=$(mktemp -d)
python3 -I -B -X utf8 replay.py --sources
targets=$(python3 -I -B -X utf8 replay.py --cache-modules)
lake exe cache get $targets
lake env python3 -I -B -X utf8 replay.py --preflight
lake env python3 -I -B -X utf8 replay.py --probe "$work/imports"
lake env python3 -I -B -X utf8 -u replay.py --output "$work/proof"
~~~

With a populated cache, the executable and package directory can instead be specified explicitly. Each package must be checked out at its detached revision with its objects under `.lake/build/lib/lean`. Use new output directories outside the problem and the package directory. On Windows, use `py -3` in place of `python3`. From this directory with PowerShell and a populated `.lake/packages`, for example,

~~~powershell
$lean = Join-Path (lean --print-prefix) 'bin/lean.exe'
$packages = (Resolve-Path -LiteralPath '.lake/packages').Path
$work = Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString('N'))
py -3 -I -B -X utf8 replay.py --sources
if ($LASTEXITCODE) { throw 'Source check failed' }
py -3 -I -B -X utf8 replay.py --lean $lean --packages $packages --preflight
if ($LASTEXITCODE) { throw 'Library check failed' }
py -3 -I -B -X utf8 replay.py --lean $lean --packages $packages --probe "$work/imports"
if ($LASTEXITCODE) { throw 'Import probe failed' }
py -3 -I -B -X utf8 -u replay.py --lean $lean --packages $packages --output "$work/proof"
if ($LASTEXITCODE) { throw 'Proof check failed' }
~~~

`--sources` verifies the recorded inputs. `--preflight` checks the compiler, detached revisions and object locations. `--probe` imports the 19 upstream modules together with an empty project object directory and runs the [example checks](../verification/README.md). Only `--output` builds the proof. It starts with no project objects and compiles one module at a time, with warnings as errors. The final line starts with `PASS reflected-transversals replay`, followed by the digest of `receipt.json` and elapsed seconds. A clean run can take several minutes. Times, local paths and compiled bytes can vary.

The local Windows check used a partial upstream cache with three separately supplied Mathlib modules, `Mathlib.Algebra.Order.Star.Real`, `Mathlib.Basic.NNReal.Star` and `Mathlib.Combinatorics.SimpleGraph.Metric`. The optional local setup in [buildproof.py](buildproof.py) checks all five artifacts of each against their digests, forbids shadowing a cached copy and is disabled in hosted runs. These are dependencies of the ordinary cache targets. The public command uses the upstream cache directly.

## Evidence produced

* [sources.json](sources.json) fixes the 88 modules and their imports. `build.jsonl` and `objects.json` record source, log and artifact digests. The five modules using Lean’s module system each supply five artifacts.
* The shared referee compares 29 statements with their named proofs. [Inventory](checks/joint/Inventory.lean.in) reads the 88 modules together. [evidence.py](evidence.py) checks 803 declarations including 683 theorems, their owners, dependencies and transitive axioms. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The `STEPS` table in that script lists required proof dependencies. [proof-map.json](proof-map.json) pins the check inputs and the expected example output.
* Fourteen [test programs](batches.json) check the inventory, original types, 29 altered types and a [reader’s use of the results](checks/reader/Client.lean.in). Three further changes to the coefficient, minimum size and complement appear in the last three of those programs. Each requires its specific diagnostic. A type rejection means the supplied proof does not have the altered type. It does not decide whether a different proof could establish the altered claim.
* `tests.jsonl`, `referee.log` and `receipt.json` bind the tests to the build. The [Python examples](../verification/README.md) are independent of the Lean proofs.
