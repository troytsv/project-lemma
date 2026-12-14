# Longest Zebra Paths on Seven and Eight Rows

[Paper 025](https://troytsv.github.io/project-lemma/papers/025/) · [Challenge](Zebra025Comparator/Challenge.lean) · [Solution](Zebra025Comparator/Solution.lean) · [Credit and correspondence](formalization.yaml)

A path may start and finish anywhere. Crossings are allowed. Length counts the squares visited, including the start. In Lean an injective map from the visit indices into the rectangle gives the path. Consecutive squares have squared distance 13. The only decomposition into two integer squares is 4 + 9 up to order, so the absolute coordinate changes are two and three.

## Maximum number of visits

| Rows | Widths starting at zero | Maximum from then on |
| --- | --- | --- |
| 7 | 0, 1, 1, 3, 12, 29, 36, 39 | $6n$ for $n\ge8$ |
| 8 | 0, 1, 1, 3, 12, 34, 41, 48, 55 | $8n$ minus 7, 7, 8, 9, 8, 7 in order of $n$ modulo 6 for $n\ge9$ |

Both starting widths are sharp. Every shorter length occurs by restriction, including the empty path. The statements cover both orientations. For example, [Kumar’s 111 visits on eight rows and fifteen columns](https://www.bestproblems.it/bppdf/BP120.pdf#page=25) meet the bound $120-9=111$. Six more columns raise the maximum to 159.

## How the bounds meet

On seven rows every jump touches one of the three middle rows. A path with $6n+1$ visits would have to alternate unmarked and marked squares, using every mark. Since each jump changes colour, this would put all marks on the same colour, which is impossible. Equality forces [the schedule of middle visits](Schedule.lean), with a single jump inside those rows. On eight rows, [balanced covers](ModCover.lean) and [component counts](RailCore.lean) give the residue-dependent bounds. Removing marked squares splits a path into at most one more run than the number removed. A run stays in one component of the remaining graph.

The [construction](Lower.lean) starts from [seven-row](SevenSeeds.lean) and [eight-row](EightSeeds.lean) paths. Inserting six columns adds 36 or 48 visits while preserving the crossing pattern for another insertion. On seven rows each inserted column gives a [binary choice](WindowFamily.lean). When $n\ge10$, write $q=\lfloor(n-10)/6\rfloor$. The choices give at least $2^{6q}$ different visited sets with a common ordered pair of endpoints. In particular [the width-40 family](Billion.lean) has 1,073,741,824 sets from B0 to F1, the squares $(1,0)$ and $(5,1)$ in zero-based coordinates. The count distinguishes sets, so reversing a path cannot inflate it.

## Replay and provenance

With Lean 4.36.0, run the following in this directory. Lake retrieves the pinned Mathlib dependencies on a fresh machine.

    lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Tactic
    lake build

The standalone Challenge imports Mathlib and has ten deliberate exercises. The Solution imports [Schedule](Schedule.lean) and applies the ten proved results at the [published types](theorem-contracts.json). No exercise is imported by the proof. No solver or extra path data is needed.

This snapshot includes all 55 [proof modules](https://github.com/troytsv/project-lemma/tree/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/025-seven-eight-zebra-paths/formal) from [version 1.0.2](https://github.com/troytsv/project-lemma/releases/tag/seven-eight-zebra-paths-v1.0.2). It adds public module headers, exposes definitions and gives a private distance function a distinct public name. The proof sources in the release are unchanged from version 1.0.0. [Paper 009](https://troytsv.github.io/project-lemma/papers/009/) supplies the path model. The 32 modules inherited from [Paper 024](https://troytsv.github.io/project-lemma/papers/024/) include the six-row results and an earlier proof for eight by fifteen. Here [the width formula implies that example](Readback.lean).

Troy Valiyaparampil directed the research and set the verification requirements. OpenAI Codex developed the arguments, found and checked paths, wrote the proof and paper, reviewed the work and prepared this port. See [prior results and limits of the search](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/025-seven-eight-zebra-paths/PRIORITY.md). The [MIT license](../../../LICENSE) covers this snapshot. The paper uses CC BY 4.0.
