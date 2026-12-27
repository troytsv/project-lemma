# Consecutive leapers on thin rectangles

A leaper moves r squares along one axis and r+1 along the other, in either order and with either sign. On a ten-by-twelve board, for example, steps 3 and 4 allow a path of 96 distinct visits. Requiring the last visit to connect back to the first reduces this to 94.

[Challenge](Lemma037Comparator/Challenge.lean) states `Lemma037Comparator.table` using absolute coordinate differences. [Solution](Lemma037Comparator/Solution.lean) proves it via [Compare.all](Proof/CompareAll.lean). This covers Theorem 1 and the criterion for the ordered middle jump in the wide case of Theorem 2 in the [paper](https://troytsv.github.io/project-lemma/papers/037/).

## The exact statement

Let r and n be integers with r ≥ 3 and n ≥ 3r+1. Number the rows from 0 through 3r and the columns from 0 through n−1. Put D = n−(3r+1), M = (r+1)n and B = 2M. A path lists distinct squares, with each consecutive pair joined by a leaper move. A cycle has at least three visits and also permits the return to the first square. The return does not add a visit.

| Board | Maximum path visits | Maximum cycle visits |
| --- | ---: | ---: |
| D = 0 and r odd | B−r+1 | B−r−1 |
| D = 0 and r even | B−2r+1 | B−2r−2 |
| D = 1 | B−1 | B−2 |
| D = 2 and r in {3, 4, 5, 6, 8, 10} | B | B−2 |
| D = 2 and every other r | B−1 | B−2 |
| D ≥ 3 | B | B−2 |

Both maxima are attained on every indicated board. For D ≥ 3, take any ordered squares x and y in rows r through 2r and a proposed departure visit k, with visits counted from 1. Some longest path goes from x to y at visits k and k+1 exactly when the rows are r and 2r in either order, the absolute column difference is r+1, and k has the following value. If the row of x plus its column plus r is even, k is twice the ceiling of M/2. Otherwise k is twice the floor of M/2.

For r = 4, the jump (4,0) to (8,5) is impossible on a longest path at n = 15 even though B = 150 visits are possible. At n = 16 the jump occurs at visit 80 on some longest path. At n = 17 the departure visit is 86 and the reverse jump has departure visit 84. See the [boundary checks](https://github.com/troytsv/project-lemma/tree/317035d3701869bf781a89865e21fcf46c3a6366/problems/037-consecutive-leaper-paths/formal/Adverse.lean).

## Proof and scope

Every move touches the middle r+1 rows. Counting visits there and distinguishing the two families of marks constrains both length and the place of a jump with both ends in the middle. The proof uses the corner conditions and counts entries into diagonal grids for the losses near the square. It constructs the walks with explicit joins and, in the wide case, can place a specified directed middle jump.

The comparison concerns the two exact maximum lengths and the stated existence criterion. The paper also proves that each path of length B has a unique jump within the middle rows. That assertion, the separate transposition statement and the counts of different sets attaining the maximum on a square are outside this comparison.

The solution uses 209 modules from the [published source](https://github.com/troytsv/project-lemma/tree/317035d3701869bf781a89865e21fcf46c3a6366/problems/037-consecutive-leaper-paths/formal). Their local imports now begin with `Proof.`. The comparison omits example and audit files outside the required imports. The [challenge](Lemma037Comparator/Challenge.lean) gives the physical definitions explicitly, imports only a mathlib module and has one deliberate proof placeholder. Build the two modules separately in this directory with the pinned Lean 4.36.0 toolchain and mathlib dependencies.

```sh
lake build Lemma037Comparator.Challenge
lake build Lemma037Comparator.Solution
```

The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. For the original proof and manuscript checks see the [verification record](https://github.com/troytsv/project-lemma/tree/317035d3701869bf781a89865e21fcf46c3a6366/problems/037-consecutive-leaper-paths/PUBLICATION.md). The [provenance record](formalization.yaml) details the adaptation of Beluhov's splice, the earlier zebra arguments, software and review. The [MIT licence](../../../LICENSE) applies to the proof sources.

Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex developed the proofs, wrote the Lean formalization and checking programs, ran the checks, drafted the paper and prepared this comparison. Gemini Neon reviewed the mathematics and presentation of the manuscript. The review and formal checks make no claim of human peer review.
