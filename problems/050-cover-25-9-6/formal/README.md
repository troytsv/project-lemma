# Checking the lower bound of 2,213

Start with the [statement](../Statement.lean) and the [last theorem of the proof](FinalCover.lean#L12439). The ground set `S` has 25 points. For each active identifier `i ∈ I`, the image `A i` is a nine-subset of `S`. Every six-subset of `S` lies in at least one of these **active** images. The conclusion is `2213 ≤ I.card`. Two identifiers may have the same image. The values of `A` outside `I` are unrestricted. The proof gives a lower bound and does not construct a cover of this size.

[The contract](theorem-contracts.json) checks `Paper050.indexed_cover` with both types in `Type`. It applies `Assembly2213.covering_2213` directly. The latter permits two independent universe levels. It needs decidable equality on the points only. The [additional reader](audit/Cover2213Check.lean.in) compares the full type, including its binder conventions, with an independently written proposition. It also checks that the specialization uses the original theorem.

## Reading the argument

The first question to ask at [the final step](FinalCover.lean#L12439) is why no local inequality remains as a hypothesis. Follow its two inputs.

1. [The reduction](FinalCover.lean#L12416) assumes at most 2,212 active identifiers. [Normalization](FinalCover.lean#L129) takes their images, then adds distinct nine-sets until there are exactly 2,212. Coverage survives both operations. [The contradiction](FinalCover.lean#L12393) uses the global count, including [the eight-set estimates](FinalCover.lean#L12329), once the sum of local balances is nonnegative.
2. [The local proof](FinalCover.lean#L12052) establishes this sign on the normalized family. Removing a five-set from each block through it leaves four-sets on twenty points. The proof combines [an intersection inequality](FinalCover.lean#L5474), [transfers between five-sets](FinalCover.lean#L8970) and [bounds for the remaining cases](FinalCover.lean#L11997). It needs the sum over the five-sets, so individual terms may be negative.

[CoverFaces](CoverFaces.lean) counts incidences by identifier. [JohnsonSquares](JohnsonSquares.lean) proves positivity by an integer sum of squares. [FaceKernels](FaceKernels.lean) combines them. Its `indexed20` is used on the four-sets above. [FinalCover](FinalCover.lean) imports this third module. No proof module imports another paper.

The two packed tables in [Walks](FinalCover.lean#L3333) and [LocalCost](FinalCover.lean#L7109) use 12 bits per cell. The proof checks the inequalities needed for the walk bound and [identifies the two readings](FinalCover.lean#L11583). It needs no assumption that these entries are optimal. See the [companion checks](../verification/README.md) for a separate arithmetic calculation and a covering example.

## Reproducing the proof

Use the full source tree, including the license and the four shared referee scripts listed in [sources.json](sources.json). Begin with clean source directories without Python bytecode or prebuilt project objects. Use Python 3.11 or later without optimization. The [toolchain](lean-toolchain) is Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [Lake manifest](lake-manifest.json) pins nine packages, including Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

From this directory in a POSIX shell, with that toolchain available, run

~~~sh
set -eu
work=$(mktemp -d)
python3 -I -B -X utf8 replay.py --sources
targets=$(python3 -I -B -X utf8 replay.py --cache-modules)
lake exe cache get $targets
lake env python3 -I -B -X utf8 replay.py --preflight
lake env python3 -I -B -X utf8 replay.py --probe "$work/imports"
lake env python3 -I -B -X utf8 -u replay.py --output "$work/proof"
~~~

The cache command fetches the upstream dependencies. For a prepared cache, supply the compiler and the directory containing the nine detached package checkouts explicitly. For instance, on Windows with PowerShell, set `$lean` to the full path of the compiler, `$packages` to that directory and `$work` to a writable directory outside this problem and the cache. Use fresh output names.

~~~powershell
py -3 -I -B -X utf8 replay.py --sources
if ($LASTEXITCODE) { throw "Source check failed" }
py -3 -I -B -X utf8 replay.py --lean $lean --packages $packages --preflight
if ($LASTEXITCODE) { throw "Library check failed" }
py -3 -I -B -X utf8 replay.py --lean $lean --packages $packages --probe "$work/imports"
if ($LASTEXITCODE) { throw "Import probe failed" }
py -3 -I -B -X utf8 -u replay.py --lean $lean --packages $packages --output "$work/proof"
if ($LASTEXITCODE) { throw "Proof replay failed" }
~~~

Only `--output` runs the proof. The [driver](replay.py) builds four objects in order with one Lean thread, checks the statement and runs the shared referee on all four. The two main readers run in separate processes to keep memory bounded. The replay trusts the compiler, its kernel and the upstream libraries. It checks the stated checkout revisions and import locations, without rebuilding the libraries from source.

## Interpreting the evidence

A complete run ends with `PASS 050`, the counts and the SHA-256 of `receipt.json`. Compare that file with `build.jsonl`, `objects.json`, `tests.jsonl`, `referee.log` and the logs under `checks/`. The ledgers bind sources, commands, parent objects, outputs and diagnostics for this run. The separate client object is used only by the final test.

* [CoverReports](audit/CoverReports.lean.in) imports the finished proof and prints the [280 named axiom reports](audit/expected-axioms.txt) in order. The shared referee also checks every local kernel declaration. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
* [CoverOwners](audit/CoverOwners.lean.in) imports the proof and records the owner and dependencies of each declaration. [CoverReplay](audit/CoverReplay.lean.in) instead imports only the four direct Mathlib modules at trust level zero and reads the four local objects as data. It checks the ordered imports, rejects collisions and unsafe or partial declarations, then asks Lean's kernel to regenerate every local declaration. It compares the new entries, including generated constructors and recursors, with the inputs. Looking up an already imported theorem would be insufficient. The `Nat.add_comm` control shows the difference.
* [The log reader](evidence.py) compares both inventories. It expects 2,278 kernel declarations, including the level-zero specialization. The original theorem reaches 2,029. The reader follows proof terms to both inputs of the final step. Deleting the edge to `all_local_paid` in the dependency graph must leave the conditional reduction reachable and lose the payment proof.
* [The client](audit/Cover2213Client.lean.in) uses arbitrary point and identifier types, a numbered model and a repeated-image example. In the example, changing one active image loses exactly one six-set while a duplicate image remains. [The type checks](audit/Cover2213Check.lean.in) reject five changes to the statement, including a bound of 2,212 and an extra assumption of injectivity. A type mismatch need not make a proposition false. Dropping the active-identifier condition on witnesses really does fail. Take no active identifiers and let every finite set name itself.

The [archive reader](../verification/audit_exact_archive.py) checks the edition and the [hosted record](../verification/hosted_replay.py) separately. A local proof receipt alone makes no statement about a hosted run or release.
