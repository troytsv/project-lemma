# Completing 39 six-sets on twenty points

A packing here is a **set** of six-element subsets of a fixed twenty-point set. Two different blocks may meet in at most two points. Equivalently no triple occurs twice. The family and each block are finite sets in [Twenty.lean](Twenty.lean).

## Where to start

[Statement.lean](../Statement.lean) lists the 48 propositions. Each comment gives the name of its proof. The [contract inventory](theorem-contracts.json) pairs those names with their expected types. For example, the ID `one-family` corresponds to `claim_one_family` in the statement sheet.

| Question | Lean entry points | Conclusion |
| --- | --- | --- |
| Which block is missing? | [ReadShort.actual_row, unique_row and result](ThirtyClient.lean) | Exactly six points have degree eleven. They form the unique new block. The resulting 40-block family is the unique extension on these labels. |
| Does the assertion extend to 38? | [ReadSharp.result and next_size](SharpClient.lean) and the [model client](audit/Model.lean.in) | A 38-block packing can be maximal under inclusion. Another 38-block packing extends twice. |
| What happens at 40? | [ReadTwenty.bound, meetings and counterexample](TwentyClient.lean) | This is the maximum. Distinct blocks of an optimum meet in zero or two points. Two optima are inequivalent even under arbitrary permutations of the points. |
| How many blocks can different optima share? | [ReadAgreement.limit and example_pair](SharpClient.lean) | At most 36 on the same labels. The two displayed optima attain 36. |

At 39 the quantifier ranges over **every** packing. At 38 the obstruction is existential. Any fixed 37 blocks lie in at most one optimum, since two such optima would share at least 37 blocks. The [model client](audit/Model.lean.in) checks this consequence directly. Existence can already fail at 38. The two inequivalent optima give no classification of all optima.

## Proof map

[TwentyCap](TwentyCap.lean) bounds the number of blocks through a point by twelve. [TwentyDeficit](TwentyDeficit.lean) bounds the family avoiding a point by 28 and identifies the only possible new block. [TwentyBase](TwentyBase.lean), [TwentyStars](TwentyStars.lean) and [TwentyCore](TwentyCore.lean) describe the local four-point groups. [TwentyResidual](TwentyResidual.lean) counts the low-degree points in a block avoiding such a group. [TwentyFit](TwentyFit.lean) shows that the proposed block meets every old block in at most two points. [TwentyAll](TwentyAll.lean) combines necessity and existence.

[TwentyOdd](TwentyOdd.lean) gives a relabelling obstruction. A five-point set meets every block of the plain packing evenly. Six blocks of the mixed packing count each point oddly. Pulling the five points back under a supposed relabelling would make the same incidence total even and odd. [TwentyData](TwentyData.lean) certifies the boards. The general common-block bound in [SharpClient](SharpClient.lean) uses the degree and intersection restrictions on two arbitrary optima.

## Check a concrete extension

Lean uses `Fin 20`. Bit $i$ represents printed point $i+1$, starting with the least significant bit. Delete `0x0033c` and `0x003c3` from the plain packing. Restore `0x003c3` first. The points of degree eleven are now $3,4,5,6,9,10$, exactly `0x0033c`. Restoring that block recovers the plain packing.

The [model client](audit/Model.lean.in) checks the predicates, decoded boards, both outcomes at 38, the 39-to-40 extension, and the pair with exactly 36 common blocks. This pair rules out the stronger upper bound of 35. The [separate example program](../verification/examples.py) constructs the blocks from the group rule on points 1 through 20 and tests for repeated triples. Its eight lines are checked in both the probe and full replay.

## Replay from the source tree

Use the whole source tree, including the repository license and shared referee scripts. The driver needs Python 3.11 or newer without optimization, Lean 4.36.0 and the nine revisions in [lake-manifest.json](lake-manifest.json). For a fresh Linux checkout with the pinned toolchain available, run the following in Bash from the repository root. The cache step can download dependencies.

```bash
set -euo pipefail
cd problems/052-twenty-point-completion/formal
python3 -I -B -X utf8 -u replay.py --sources
work=$(mktemp -d)
python3 -I -B -X utf8 -u replay.py --cache-modules > "$work/cache-modules.txt"
read -r -a libs < "$work/cache-modules.txt"
lake exe cache get "${libs[@]}"
lake env python3 -I -B -X utf8 -u replay.py --preflight
lake env python3 -I -B -X utf8 -u replay.py --probe "$work/imports"
lake env python3 -I -B -X utf8 -u replay.py --output "$work/proof" | tee "$work/lean-replay.log"
```

For a prepared cache, omit the download and run the Python commands directly, adding `--lean /path/to/lean --packages /path/to/packages`. The package directory must contain the detached checkouts and their library objects. The probe and proof directories must each be absent and outside the problem and cache. Verifying checkout revisions does not authenticate prebuilt library objects.

A successful full replay ends with `PASS 052 | 14 modules | 48 contracts | 48 alterations | 3 direct rejections` followed by the SHA-256 of `proof/receipt.json`. The receipt binds the compiler record, build and test ledgers, object hashes, referee output and example log. Each application of the driver rechecks the [source map](sources.json). Source checks and the import probe alone cannot certify the theorems.

## What the checks establish

* [The builder](buildproof.py) creates fourteen fresh project objects in dependency order. It checks nineteen local import edges, all three direct Mathlib imports and the parent hashes. The ordinary completion proof uses the branch ending at `ThirtyClient`.
* [The driver](replay.py) checks the proof declarations and the separate statement sheet using the repository referee. It also asks the Lean kernel to compare each theorem with its contract and one [specified change](alterations.json). Both types must elaborate. A mismatch establishes a different type. For example, dropping uniqueness gives a weaker proposition which may still be true.
* The three wrong clients try to use the 39-block guarantee at 38, the negative renaming verdict as a positive one, and the 38-block obstruction at 39. Each must produce exactly its own [diagnostic](audit/rejections.txt). A timeout or unrelated error fails the check.
* [The inventory](audit/Inventory.lean.in) checks module ownership, declaration kinds, bodies and dependencies. [The reader](evidence.py) checks proof-body paths and compares the recovered axioms for each theorem with the referee. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The two requests for `Twenty.upper` belong to separate clients.

The verification code adapts the Project Lemma replay and inventory checks used for Problems 043, 048 and 051. The [hosted reader](../verification/hosted_replay.py) compares Linux records against the checked-out source. Authentication of the supplied run is a separate step.
