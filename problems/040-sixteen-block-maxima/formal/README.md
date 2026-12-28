# Replaying the sixteen-block proof

Start with the two propositions at the top of [Statement.lean](../Statement.lean). The actual theorems are [`Capacity16.threshold` and `Capacity16.design`](C16Sharp.lean). The first permits sixteen indexed blocks of size at most $k$, with empty or repeated blocks. The second asks for **at most** sixteen distinct blocks of size exactly $k$ and requires $k\le v$. Both take $k\ge3$ and cover every pair of distinct people. They decide feasibility with this budget. They leave open which smaller budgets suffice.

The difference matters even for $k=3$. Two people fit in an indexed block, but there is no three-element subset. On three people, one full block covers all the pairs. To inspect the ordinary constructions, the exceptional one and the failed extension without Lean, use the [short checks](../verification/README.md).

## Running the verifier

Use the source archive or the tree at `sixteen-block-maxima-v1.0.0`. Preserve its layout. From the repository root, check the companion files with `sha256sum -c problems/040-sixteen-block-maxima/MANIFEST.sha256`. The [manifest](../MANIFEST.sha256) includes the shared proof tools. The two hosted receipt readers, the paper and the manifest itself have separate release checks.

Use Python 3.11 or later with assertions enabled. [The toolchain](lean-toolchain) is Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [Lake manifest](lake-manifest.json) pins nine packages, including mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Keep a short root path and avoid a path-list separator in it.

In a POSIX shell with the pinned Lean toolchain available, start from the repository root. The cache command uses the twelve direct Mathlib imports and their dependencies. Lean itself supplies the additional direct import `Init`.

~~~sh
set -eu
cd problems/040-sixteen-block-maxima/formal
work=$(mktemp -d)
python3 -I -B -X utf8 replay.py --sources
targets=$(python3 -I -B -X utf8 replay.py --cache-modules)
lake exe cache get $targets
lake env python3 -I -B -X utf8 replay.py --preflight
lake env python3 -I -B -X utf8 replay.py --probe "$work/imports"
lake env python3 -I -B -X utf8 -u replay.py --output "$work/proof"
~~~

For an offline run with an existing cache, pass the Lean binary and directory containing the nine detached package checkouts. The output must be a new directory outside the problem and its dependencies. On Windows use `py -3` in place of `python3`.

~~~sh
python3 -I -B -X utf8 replay.py --lean /path/to/lean --packages /path/to/packages --preflight
python3 -I -B -X utf8 replay.py --lean /path/to/lean --packages /path/to/packages --probe /new/path/imports
python3 -I -B -X utf8 -u replay.py --lean /path/to/lean --packages /path/to/packages --output /new/path/proof
~~~

The probe loads all thirteen direct imports at once and runs the finite checks. Only the full command rebuilds the proof. It creates an empty object directory, compiles the 531 project modules serially with warnings treated as errors, and requires a silent compiler log for each one. It records source hashes, direct parent hashes, outputs and timings. It ignores any caller-supplied Lean import path. A successful run ends with `PASS sixteen-block replay` and the SHA-256 of `receipt.json`. Keep the complete output directory, including `build.jsonl`, `objects.json`, `tests.jsonl` and `referee.log`.

## Reading the proof

[The contract inventory](theorem-contracts.json) names each of the 28 statements below. [The source inventory](sources.json) gives the compilation order and direct imports. In [EightRule.lean](EightRule.lean) the earlier filename in the opening comment records the origin of some rules. All rules used here are present in the archive.

| Statement IDs | Mathematical step and proof sources |
| --- | --- |
| `threshold`, `design`, `local-bound` | [C16Sharp](C16Sharp.lean) supplies the local estimate from the classification and the integer argument on the **same** family and weights. It proves both threshold statements with no unfilled premise. See the definitions in [C16Board](C16Board.lean). |
| `lower`, `achieve` | [C16Lower](C16Lower.lean) verifies the 27 ordinary seeds, the step of 93 people for 27 extra places per block, and the separate 44-person construction. [C16Conclude](C16Conclude.lean) restricts to smaller populations. [C16Distinct](C16Distinct.lean) gives full blocks when $k\le v$. |
| `extend`, `distinct` | [C16Full](C16Full.lean) enlarges blocks and removes duplicates in one direction, then lists the distinct blocks and supplies empty slots in the other. [C16Distinct](C16Distinct.lean) combines this equivalence with the indexed result conditional on the local estimate. |
| `fields`, `price`, `absent`, `max` | [C16Group](C16Group.lean) groups people by their incident block sets. [C16Exit](C16Exit.lean) applies [LocalBound](C16ExitSpec.lean) in two different ranges and invokes [the first-forbidden-population argument](C16Conclude.lean). |
| `exclusion` | [EightNo](EightNo.lean) excludes 27 people at capacity 8 on the original blocks. The proof traverses 2,612 certified transitions. |
| `rf-at-book`, `rf-reaches-book`, `rf-unit-data` | [RFIndex](RFIndex.lean) and [RFForms](RFForms.lean) carry a selection of six types to a verified representative by a label permutation. [Normalization by $k$](RFScale.lean) preserves the population comparison. |
| `rf-unit-of-suffixes`, `rf-weighted-of-suffixes`, `rf-unit-forms`, `rf-weighted-forms` | [RFForms](RFForms.lean) states the intermediate results with the remaining finite input explicit. [RFResult](RFResult.lean) supplies that input and proves the real and integer versions. The real version counts four-element sets of the ambient family even if their weight is zero. [Forms](LJForms.lean) uses inclusion for the eight-set alternative and equality in each of the three seven-set alternatives. |
| `named-rows`, `whole-family` | [IXMove](IXMove.lean) matches the named patterns and transports the entire weighted family under the permutation. |
| `eight-integer`, `same-triangle`, `grid-equality`, `tetra-equality`, `four-forms` | [IXResult](IXResult.lean) proves the four integer implications and joins them with the eight-set estimate and the triangle normalization as explicit inputs. |
| `eight-geometry`, `weighted-forms` | [IXEight](IXEight.lean) proves the eight-set estimate. [IXFinal](IXFinal.lean) also supplies [triangle normalization](TriReady.lean), discharging both inputs. |

In the local estimate the condition $24k\le7v$ guards the numerical alternatives. It does **not** guard the three exclusions at $(k,v)=(19,65),(24,82),(40,137)$. In particular $12\cdot82=41\cdot24$. [The cutoff proof](C16Sizes.lean) handles equality $7v=24k$ separately. At the first forbidden size this equality occurs only at $k=7,14,35$. None is a multiple of 21. The attainable pair $(21,72)$ illustrates why the divisibility alternative matters.

## What the replay checks

The shared [referee](../../../tools/skills/project-lemma-publication/scripts/referee_replay.py) runs the declaration gate, audits every project module and checks the statement sheet against the actual theorems. For the proof and the expected proposition it permits only `propext`, `Classical.choice` and `Quot.sound`. The exact reports are in [reports.txt](reports.txt).

[Inventory](checks/joint/Inventory.lean.in) reads 20,992 declaration occurrences with 20,976 distinct names, including 12,186 distinct kernel theorems. For the 13 [names with multiple owners](aliases.json), it compares all 29 occurrences with the imported copies, checks the universe parameters, type and proof, and submits each proof under a fresh name to the kernel. [Alias](checks/joint/Alias.lean.in) checks that the same proof fails against the wrong proposition. The [evidence reader](evidence.py) separately follows local dependencies, checks the origins and axiom sets of 1,444 direct upstream references, and requires all compiler-generated implementation flags to be outside the theorem closures.

[The dependency check](spine.py) follows proof bodies separately from types. Among other tests, it requires all 234 prefix transitions, 128 high-weight comparisons, 1,225 low-weight rows with 1,505 page checks, and 23 integer trees with 93 pieces. It removes two required edges in copies of the graph to check that the reader detects the loss. [Changed](checks/joint/Changed.lean.in) must reject each of 84 specified alterations by a type comparison. [Literal](checks/joint/Literal.lean.in) contains 51 boundary checks. A crash, a timeout or an unrecognized diagnostic fails the replay.
