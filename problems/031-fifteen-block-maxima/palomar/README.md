# The Maximum Order of a Pair Covering with Fifteen Blocks

Let N(k) be the maximum number of points whose pairs can be covered by fifteen blocks of size at most k. Put a = ⌊5k/24⌋ and F(k) = max{3k + ⌊9a/5⌋, 4k − 3(a + 1)}. For k ≥ 13, N(k) = F(k) except that N(26) = 86. The unmodified formula holds from 27 onward, and this starting point is optimal.

The maximum for all capacities from 13 onward, the least starting point for the unmodified formula and a conditional extension to all capacities.

- [thirteen_up](Lemma031Comparator/Challenge.lean) — For k ≥ 13, fifteen blocks of capacity k suffice precisely up to F(k) points, except at k = 26 where the maximum is 86.
- [first_tail](Lemma031Comparator/Challenge.lean) — The identity N(k) = F(k) holds for every k ≥ K exactly when K ≥ 27.
- [small_inputs](Lemma031Comparator/Challenge.lean) — Assuming the two exclusions at (40, 12) and (23, 7), the same corrected formula holds for every k ≥ 2, and N(0) = N(1) = 1.

[Challenge](Lemma031Comparator/Challenge.lean) states the results with intentional proof holes. [Solution](Lemma031Comparator/Solution.lean) supplies their proofs from the [released development](https://github.com/troytsv/project-lemma/tree/4c19674e99ab89f8ab1e552411d4d4b59566e154/problems/031-fifteen-block-maxima/formal).

Only the extension to all capacities assumes the earlier exclusions for 40 points at capacity 12 and 23 points at capacity seven. The assumptions are explicit implications in Lean. Empty and repeated blocks are allowed.

[Paper and verification record](https://troytsv.github.io/project-lemma/papers/031/) · [Provenance](formalization.yaml)
