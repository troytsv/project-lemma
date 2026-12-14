# Longest Zebra Paths on Four Exceptional Rectangular Boards

[Paper 009](https://troytsv.github.io/project-lemma/papers/009/) · [Challenge](Zebra009Comparator/Challenge.lean) · [Solution](Zebra009Comparator/Solution.lean) · [Credits and theorem names](formalization.yaml)

A zebra may start and finish anywhere. Each jump changes one coordinate by two and the other by three, in either direction. Jumps may cross. A square may be visited only once. The starting square counts.

| Board | Maximum squares | Missed | Upper-bound proof |
| --- | ---: | ---: | --- |
| 5 × 11 | 54 | 1 | [Full board](Zebra009/B5x11Check.lean) |
| 5 × 12 | 59 | 1 | [Full board](Zebra009/B5x12Check.lean) |
| 5 × 13 | 63 | 2 | [Every single omission](Zebra009/B5x13Check.lean) |
| 15 × 9 | 133 | 2 | [Every single omission](Zebra009/B15x9Check.lean) |

The Challenge describes a path by an injective function from the visit indices into the board. Consecutive coordinates satisfy the two step equations in either order. Each of the four statements in Theorem 1 requires both a path of the stated size and a bound on every path. The Solution proves the step equations equivalent to [the published move rule](Zebra009/Path.lean) and applies [the four maxima](Zebra009/Problem009.lean).

## Why the upper bounds hold

Cut any longer path down to one visit beyond the proposed maximum. Connect its ends to a new vertex to form a cycle. Every vertex on that cycle has two neighbors, and every cut separating two visited vertices must be crossed at least twice. The [weighted inequality](Zebra009/CycleBound.lean) combines those requirements. On 5 × 11, for example, a cycle through all squares and the new vertex needs score at least 14. The edges can supply at most 12. On the two boards with two missed squares, the proof checks every possible location of the one omitted square on a hypothetical longer path.

## Relation to earlier work

[Theorem 8 of Mohd Yusof, Ong and Wong](https://doi.org/10.3390/math14142601) excludes these four boards from its open-tour classification. [Jelliss, page 31](https://www.mayhematics.com/ktn/KTN10_Leapers.pdf#page=31) had ruled out full open tours on 5 × 11 and 5 × 13 and a closed tour on 5 × 12. Awani Kumar studied longest paths on five-rank boards and published a study of nine-rank boards. The [literature review](https://github.com/troytsv/project-lemma/blob/zebra-paths-v1.0.4/problems/009-zebra-paths/solution/PRIORITY.md) could not establish historical priority for these exact values. [Paper 024](https://troytsv.github.io/project-lemma/papers/024/) treats six rows and [Paper 025](https://troytsv.github.io/project-lemma/papers/025/) treats seven and eight rows. Neither supplies any part of this proof.

## Replay

From this directory, with Lean 4.36.0 and Lake, run

    lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Tactic
    lake build

The Challenge imports only Mathlib and has four deliberate exercises. The Solution uses the fourteen [released Lean modules](https://github.com/troytsv/project-lemma/tree/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/009-zebra-paths/formal). This adaptation adds public module headers and qualified imports, exposes four local lemmas in BoardBound and renames the private distance function to zebraDistance for the comparison proof. All path and certificate data are in Lean. The Solution has no dependency on the Challenge or an external solver.
