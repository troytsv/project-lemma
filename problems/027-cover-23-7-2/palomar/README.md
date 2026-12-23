# Covering All Pairs of 23 Points with Seven-Element Sets

Covering every pair of 23 points takes exactly 16 blocks of size at most seven. With 13, 14 or 15 such blocks the largest possible number of points is 22. Allowing a single eight-point block makes 15 blocks sufficient for 23 points.

The covering number at 23 points, the common maximum for three block counts and a mixed-size construction.

- [minimum_on_twenty_three](Lemma027Comparator/Challenge.lean) — A pair covering on 23 points with m blocks of size at most seven exists exactly when m ≥ 16.
- [three_equal_maxima](Lemma027Comparator/Challenge.lean) — For each m from 13 through 15, a pair covering on n points with m blocks of size at most seven exists exactly when n ≤ 22.
- [one_extra_place](Lemma027Comparator/Challenge.lean) — One block of size eight and fourteen blocks of size seven can cover all pairs on 23 points.

[Challenge](Lemma027Comparator/Challenge.lean) states the results with intentional proof holes. [Solution](Lemma027Comparator/Solution.lean) supplies their proofs from the [released development](https://github.com/troytsv/project-lemma/tree/c7afe66f5b839cc629d69517b4913500a5d5a0ca/problems/027-cover-23-7-2/formal).

The first two statements allow repeated blocks and unused places. Short blocks on 23 points can be enlarged to size seven. The separate distinctness assertions for the exhibited uniform coverings are outside the selected claims.

[Paper and verification record](https://troytsv.github.io/project-lemma/papers/027/) · [Provenance](formalization.yaml)
