# Verifying the two widths

The [statement sheet](../Statement.lean) uses a map from visit indices to physical squares. Injectivity excludes repeats. Consecutive squares have squared distance 13. [Physical.lean](Physical.lean) identifies this with the two allowed coordinate changes. No boundary, symmetry, start or finish constraint is imposed in the maximum problem.

| Statement in the paper | Contract | Lean declaration |
| --- | --- | --- |
| Theorem 1, every length in both orientations | width-7, width-8 | ZebraWidths.sizes7, ZebraWidths.sizes8 |
| Both maximum tables | maxima | ZebraWidths.maxima |
| Least widths for the two formulas | onsets | ZebraWidths.onset |
| The first square on a 39-square path at width seven is odd | corner-colour | Corners.minority |
| 111 on 8 × 15, 159 on 8 × 21 | eight-by-15, eight-by-21 | Reader.original, Reader.nextCase |
| At least 1,073,741,824 distinct sets from B0 to F1 on 7 × 40 | distinct-sets | Choices.billion |
| Middle-row positions on every optimal seven-row path from width eight | forced-positions | ZebraWidths.schedule |
| Theorem 2, one common pair of endpoints for all masks at each width | free-columns | Splice.Windows.family |

The [width tables](Widths.lean) are given explicitly as arrays, checked against the functions in [Answer.lean](Answer.lean). A path of any positive attainable length yields all shorter lengths by restriction. The zero-width board admits the empty path. Statement indices start at zero, printed visits at one.

For the [seven-row pattern](Schedule.lean), let $b$ be the starting parity and $t=2\lfloor(3n+b)/2\rfloor$. The marked visit indices below $t$ are exactly the odd ones, and at or above $t$ exactly the even ones. The sole jump within C, D, E therefore starts at printed visit $t$. On 7 × 7 the suffix argument for 38 from even is the direct consequence of removing the first odd visit.

In [WindowFamily.lean](WindowFamily.lean) the index set comprises all binary functions on the inserted columns. Its size is $2^{6q}$. The endpoints are quantified before the function selecting a path. Injectivity applies to the range of the path, so a reversal alone cannot count a second time. [Billion.lean](Billion.lean) independently checks a concrete family indexed by the stated integer. Neither count is an upper bound.

The proof imports 32 modules from [the 024 release](https://github.com/troytsv/project-lemma/releases/tag/six-row-zebra-paths-v1.0.0), included here as source. The earlier individual board in Kumar8 is an inherited dependency. The general eight-row progression uses [RailCore](RailCore.lean) and [RailEdge](RailEdge.lean). The short-board proofs may partition by width differently from the printed argument. The contracts check the statements, not identity of the two derivations.

## Replaying the proof

Use the complete extracted source archive with its shared tools, Python 3.11 or later, Git and [Lean 4.36.0](lean-toolchain). From this directory retrieve the pinned dependencies if needed and run the proof.

    lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Tactic
    lake env python3 -B replay.py

Alternatively, use --lean with the matching executable and --packages with the directory of the nine [pinned Lake checkouts](lake-manifest.json). Use --output with a fresh directory outside the sources to retain all compiler objects and logs.

[The replay](replay.py) checks the 55-module import closure at Schedule and its [hashes](sources.json) after newline normalization. It builds each project module from source with one compiler worker, then checks the [ten expected propositions](theorem-contracts.json) and their statement sheet. The [referee scripts](../../../tools/skills/project-lemma-publication/scripts/referee_replay.py) audit the transitive axioms, allowing only propext, Classical.choice and Quot.sound. All [38 altered types](changed-types.json) must elaborate and fail exactly at their own comparison. A mismatch tests the specification and need not imply a false proposition.
