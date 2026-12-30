# Replaying the affine-cover proof

The first of the [39 propositions](../Statement.lean) asks for **one minimum subset of the original indices** satisfying every affine bound at once. The inputs allow zero-weight indices, repeated sets and points outside the target. Every point in the target must have real load at least one. The sum is over the given indices, even when sets coincide.

For covering designs go directly to [LineApplied](LineApplied.lean). The proof uses the sets of missing meeting labels. `meeting_line` consumes the proved inequality. In particular `meeting3744` has no outstanding hypothesis about a line or a previously computed covering number. The parameter $r$ is an index of the inequality. It does not constrain the number of meetings any one person misses.

The general design statement is cross-multiplied. Since the omission count and the coefficient $b_r$ are positive and the number of labels is an integer, it gives exactly the ceiling in Corollary 2. The numerical statements quantify over actual finite point and meeting sets. The regular-family statement uses the maximum in each tail in place of a limit operator.

## Clean replay

Use Python 3.11 or newer with assertions enabled, [Lean 4.36.0](lean-toolchain) at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and the [nine pinned libraries](lake-manifest.json), including Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Keep the paths through `problems/042-affine-cover-inequalities` and the repository's `tools/skills/project-lemma-publication/scripts`. The shared referee and license belong to the source tree. The verifier checks their digests. Keep working paths short and avoid the platform's path-list separator.

In the repository root of the source tree, the following commands check the inputs and obtain the cache for the 19 direct Mathlib imports and their dependencies. The cache step needs access to the upstream packages. Once the cache is populated, the proof checks run locally.

~~~sh
set -eu
cd problems/042-affine-cover-inequalities/formal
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

`--sources` verifies the recorded inputs. `--preflight` checks the compiler, detached revisions and object locations. `--probe` imports the 19 upstream modules together with an empty project object directory and runs the two [finite checks](../verification/README.md). Only `--output` builds the proof. It starts with no project objects and compiles one module at a time, with warnings as errors. The final line starts with `PASS affine-cover replay`, followed by the digest of `receipt.json` and elapsed seconds. A clean run can take several minutes. Times, local paths and compiled bytes can vary.

The local Windows check used a partial upstream cache with three separately supplied Mathlib modules, `Mathlib.Algebra.Order.Star.Real`, `Mathlib.Basic.NNReal.Star` and `Mathlib.Combinatorics.SimpleGraph.Metric`. The optional local setup in [buildproof.py](buildproof.py) checks all five artifacts of each against their digests, forbids shadowing a cached copy and is disabled in hosted runs. These are dependencies of the ordinary cache targets. The public command uses the upstream cache directly.

## Reading from the paper to the proof

Each identifier selects a [contract](theorem-contracts.json). The [binding table](bindings.json) gives the original name, owner module, universe count and altered expression. [Paper042](Paper042.lean) supplies the small-universe specializations needed by the shared statement reader. The full universe-polymorphic types are also checked at the original declarations, before specialization.

| Place in the paper | Identifiers | What to inspect |
| --- | --- | --- |
| Theorem 1 | `affine-ids`, `parameters`, `first-three` | [AffineConsequences](AffineConsequences.lean) takes a minimum on the input indices and supplies the recurrence, adjacent-line comparison and first coefficients. |
| Section 2 | `rank21`, `original21`, `schedule21`, `schedule21-on` | [Original21](Original21.lean) joins the exact-load reduction, the restart and the trace argument. [Outer21](Outer21.lean) handles the restart. The two schedules specialize the first inequality. |
| Section 3 | `exact-line`, `rank-line`, `line-surplus` | [LineProof](LineProof.lean) uses [LineScalar](LineScalar.lean) and the disjoint selection. The surplus estimate is conditional on positive weights, exact loads, nonempty traces and its stated nonpayment test. Those conditions are internal to the general proof. |
| Corollary 3 | `transversal`, `degree-four` | [UniformHit](UniformHit.lean) allows edge sizes at least the given minimum and counts repeated edge occurrences in the degrees. |
| Rank and regularity | `count-mass`, `minimum-four`, `cover-four`, `cover-rank`, `regular-bound` | [UniformCover](UniformCover.lean) and [RegularFour](RegularFour.lean). The incidence bound counts only points of the target. |
| Example 4 and its consequences | `sharp-cover`, `sharp-transversal`, `regular-copies`, `regular-tail` | [SevenSharp](SevenSharp.lean), [SevenCopies](SevenCopies.lean) and [RegularFour](RegularFour.lean). For every size threshold the largest normalized value among larger positive-regular four-uniform families is exactly $12/7$. This gives the limsup in the paper. |
| Corollary 2 and Section 4 | `meeting-line`, `round-up-le`, `point-count`, `point`, `iterate`, `low-le`, `from-line` | [LineMeeting](LineMeeting.lean), [LineCertificate](LineCertificate.lean), [LineApplied](LineApplied.lean). The integer test uses the strict comparison and the coefficient sign. |
| Table 1 and the small check | `meeting105`, `meeting3744`, `schedule3063`, `direct32`, `direct42`, `direct100`, `direct104`, `direct1023`, `direct3630`, `direct10`, `scales` | [LineApplied](LineApplied.lean), [LineLinks](LineLinks.lean) and [AffineConsequences](AffineConsequences.lean). The ten-block construction is checked [separately](../verification/physical.py). The earlier comparison columns are arithmetic from cited inputs. |

## Evidence produced

* [sources.json](sources.json) fixes the 91-module order and local imports. `build.jsonl` and `objects.json` link each source and compiler log to its objects. The five modules using Lean's module system produce extra artifacts.
* The shared referee compares the 39 stated propositions to their named proofs. [Inventory](checks/joint/Inventory.lean.in) reads all 91 modules in one environment. [evidence.py](evidence.py) checks ownership, references, proof dependencies and the transitive axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The 822 declarations include 701 theorems and the five modules of [credited upstream material](../CREDITS.md).
* Among the 39 changed main contracts, 38 are rejected by exact type comparison. The remaining alteration to the first three lines is refuted in Lean. Additional tests preserve earlier comparisons and [literal examples](checks/literal/). The [triangle check](checks/trace/TriangleCheck.lean.in) proves four altered assertions false on three points. At allowance $19/4$ the two sides are both 42. Changing the denominator to five gives $783/20<42$.
* All 60 auxiliary programs must pass. The 149 changes **count repeated tests**. Of these, 129 are kernel type mismatches, five are explicit mathematical refutations and 15 compare the altered structure with the bound original and check local differences. These latter checks inspect [trace charges](checks/trace/ChargeCheck.lean.in), [trace arguments](checks/trace/TraceArgument.lean.in) and [link fields](checks/edits/LinkFields.lean.in). A type mismatch or a changed expression does not establish that the other proposition is false. Timeouts and unrecognized diagnostics fail the replay.
* `tests.jsonl`, `referee.log` and `receipt.json` bind these checks to the build. The receipt also records the outputs of [both independent Python calculations](../verification/README.md). Neither calculation is an assumption of a Lean proof.
