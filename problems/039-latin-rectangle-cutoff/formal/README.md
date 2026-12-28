# Replaying the Latin rectangle proof

Run the commands from `problems/039-latin-rectangle-cutoff/formal` in the source tree for `latin-rectangle-cutoff-v1.0.0`. From the repository root, the command `sha256sum -c problems/039-latin-rectangle-cutoff/MANIFEST.sha256` checks the proof inputs and shared verifier. The manifest covers the companion and its supporting files, excluding the manifest itself and the article. Keep the top-level license, proof verifier scripts, the enclosing problem directory and its original filenames. Use Python 3.11 or later with assertions enabled and Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [Lake manifest](lake-manifest.json) pins nine detached package revisions including mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use a short path without a path-list separator.

## Reproduction

On Linux with Lean and the pinned package sources available, request the cache for all 62 direct Mathlib imports and their dependencies. The targets include the Euler product and zeta values.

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

With an existing checkout and cache the driver itself operates offline. Supply the executable and the directory containing the nine checkouts as needed. On Windows replace `python3` by `py -3`.

~~~sh
python3 -I -B -X utf8 replay.py --lean /path/to/lean --packages /path/to/packages --preflight
python3 -I -B -X utf8 replay.py --lean /path/to/lean --packages /path/to/packages --probe ../../../cutoff-imports
python3 -I -B -X utf8 -u replay.py --lean /path/to/lean --packages /path/to/packages --output ../../../cutoff-check
~~~

Choose **separate new directories** outside the problem and its dependencies for the probe and the replay. The probe imports all 62 upstream targets together before any project compilation, checks for an incompatible Hall import and runs the finite examples. It can expose missing dependencies or excessive memory use early. Later elaboration and audits can still require more memory. Use a detached checkout with a readable `.git/HEAD` for each package. Avoid line-ending conversion of pinned files. The driver checks the toolchain commit, revisions, availability of imported modules, source hashes and possible project-module collisions. It trusts the installed compiler, its standard library and the pinned upstream builds. The import path consists of the empty project output and the libraries. Compilation is serial with warnings as errors. For a quick independent physical check without Lean run

~~~sh
python3 -I -B -X utf8 ../verification/physical.py
python3 -I -B -X utf8 ../verification/fixtures/run.py
~~~

These examples include row inversion, the direction of the minimizing comparison, ties and common row draws, exact arithmetic on residue classes, coincident and distinct rounded widths and the exponent test. They do not prove limiting claims.

## Source and proof checks

The [proof map](sources.json) lists all local imports and source digests in the 293-module uniform and rational development and the 332-module rounded development. Their intersection has 211 modules. Compile all 414 once, including the controls. The 92 files under `lower` reproduce the original lower-bound development. `Average` and `Physical` retain their original meanings. The phase calculations use `LatinPhaseAverage` and `LatinPhasePhysical`. Only `FiniteHall` requires the extra private, server and two intermediate files.

The compiler log `build.jsonl` records the direct imported object hashes and output hashes at each step. The checker loads the reader's [Statement.lean](../Statement.lean), invokes the repository's `referee_replay.py` and checks both the independently stated types and their links to the proof terms. It checks 4,405 declaration occurrences across 4,380 names. For the 21 repeated names the joint pass checks the kernel theorem type, proof and universe parameters at every occurrence. It excludes local axioms and primitive quotient declarations and inspects external dependencies transitively. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

The two original dependency graphs are checked again inside the combined graph. The route checks require the common calibration, discrepancy, realization and repair arguments where they are used. They exclude the conditional restriction estimate and verify that the rational construction uses ordered subsets independently of the quantitative copy estimate. [Three route controls](extra.py) insert forbidden dependency edges into the combined graph and the corresponding component graph. Each must fail for the expected reason and pass again after restoration. The rounded producer supplies its own signed bound. It cannot depend on a prescribed stage or the rounding it will be used to prove.

## What the changes test

[The checks](checks/) are source inputs named `.lean.in`. Each runs separately in the corresponding output subdirectory. The [schedule](batches.json) retains 97 tests grouped by proof component. It contains 425 positive records for 422 distinct theorem names and 788 altered records. The 29 principal [claims](theorem-contracts.json) and their 83 [named changes](alterations.json) are included in those counts. The [methods](alteration-modes.json) distinguish 59 direct diagnostics, 20 applications with valid neighbors, one specialized comparison and three structural comparisons. The latter three additionally have finite sensitivity tests. Every principal change has a controlled-unfolding comparison. A change test measures whether the stated interface has changed. A different proposition may still be true.

The alteration reversing the minimizing inequality merits separate treatment. There is no direct rejection of the full reversed proposition. Timeouts and memory limits count as failures of a check. [Direction](checks/threshold/Direction.lean.in) abstracts the score function in the two types, checks both specializations back at the actual imbalance and compares the closed abstractions by kernel definitional equality. A displayed two-row example gives opposite inequalities at $16/3$ and $20/3$. The original positive statement still has a direct full-type check.

The total of 814 expected diagnostics includes multiple diagnostics for some test inputs. The driver requires the correct process status and every expected message, apart from the order of graph and declaration records. A resource failure, unrelated error or partial output is a failure. Use `referee.log`, `tests.jsonl`, `checks/` and `receipt.json` in the new output to inspect what ran. Success requires an exit code of zero and the final `PASS Latin cutoff replay` line. A preflight, partial compiler log or finite fixture alone does not meet that condition.
