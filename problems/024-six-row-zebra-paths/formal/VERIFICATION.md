# Checking the six-row result

The [statement sheet](../Statement.lean) spells out the physical board, square count and jump rule. A list of visits is an injective map from a finite initial segment. Consecutive squares have squared Euclidean distance 13. [Physical.lean](Physical.lean) proves the equivalence with absolute coordinate changes 2 and 3 in either order. The endpoints are free. A crossing of two drawn jumps is allowed.

## What the contracts check

| Statement | Proof |
|---|---|
| All possible numbers of visits on both orientations, including the empty path | [ReadSix.sizes](ReadSix.lean) |
| Least width from which the two-case formula always holds | [SixRow.onset](Threshold.lean) |
| Existence at the exceptional length for widths at least 10 congruent to 2 modulo 4 | [ReadSix.realized](ReadSix.lean) |
| Exactly which visits are marked on every path of that length | [ReadSix.schedule](ReadSix.lean) |
| Exactly which consecutive pair is marked at both ends | [ReadSix.middle](ReadSix.lean) |
| The middle jump joins a middle row to a marked square of row B or E, in either direction | [SixCenter.joinRows](Central.lean) |
| Independent choices of 136 routes per strip, with fixed endpoints and occupied cells | [Weave.many](Count.lean) |

The three jump contracts assume a path of length 6n−4 on a six-row board with n congruent to 2 modulo 4. They apply at every width satisfying those hypotheses. At 2 and 6 no such path exists. Visits are numbered from one in the schedule, while the Lean indices of visits and square coordinates start at zero. Thus the jump starts at visit 3n−2 and ends at visit 3n−1.

[Every.lean](Every.lean) combines the short witnesses and upper bounds. [Tiny.lean](Tiny.lean) treats eight short widths. [Tight.lean](Tight.lean) supplies the incidence argument used by the four Limit files. At width 13 see [Forced.lean](Forced.lean) and [ShortWidths.lean](ShortWidths.lean). For long boards, [Bound.lean](Bound.lean) uses component labels outside the middle rows. [Parity.lean](Parity.lean) gives the stronger upper bound in the exceptional residue class. [Coverage.lean](Coverage.lean) and [Insert.lean](Insert.lean) supply the repeating construction. The proof of the marked schedule uses [Pairing.lean](Pairing.lean) with row reflection in [Central.lean](Central.lean).

[Path.lean](Path.lean) is unchanged from Troy Valiyaparampil’s [Project Lemma 009, version 1.0.2](https://github.com/troytsv/project-lemma/blob/zebra-paths-v1.0.2/problems/009-zebra-paths/formal/Path.lean). The inherited physical interface also imports [Kumar8.lean](Kumar8.lean). Its separate 8 × 15 result is audited with the other imported declarations and lies outside the six-row claims.

The [strip catalogue](Deck.lean) checks 136 distinct plans. [Weave](Weave.lean) checks the two orientations of each crossing and coverage of all 72 cells. [Decode](Decode.lean) recovers the inserted runs and the previous path. [Families](Families.lean) iterates and [Count](Count.lean) gives the injective family on lists of distinct coordinate pairs with squared jump distance 13. The domain consists of all functions from q positions to 136 choices. The maximum length follows from the first contract. No enumeration of all optimal paths is claimed.

## Replay

Use Python 3.11 or later, Git, the [pinned Lean toolchain](lean-toolchain) and the nine package revisions in [lake-manifest.json](lake-manifest.json). Keep the extracted repository layout so the replay can use the shared referee scripts. From this directory, populate the dependency cache if needed and run the check.

    lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Tactic
    lake env python3 -B replay.py

For an existing cache, supply the package directory and matching Lean executable directly with the options --packages and --lean. Add --output followed by a new directory outside the source tree to keep logs and compiler objects.

[The replay](replay.py) verifies the 39-module import closure rooted at Count against [SHA-256 hashes](sources.json) after converting CRLF to LF. It compiles every local module from source in a new directory, one at a time with -j1 -M4000. It runs the repository’s [referee gate](../../../tools/skills/project-lemma-publication/scripts/referee_replay.py) on the seven [expected propositions](theorem-contracts.json) and the linked statement sheet. It audits the transitive axioms of all local kernel declarations. The permitted axioms are propext, Classical.choice and Quot.sound.

Each of the [twenty-nine altered contracts](changed-types.json) must elaborate successfully and then fail its own type comparison. Changes include permitting repeated squares, replacing 13 by 5, changing a short maximum, moving the threshold and shifting the forced jump by one visit. A rejected change establishes a difference in types. The test does not require the altered proposition to be false.
