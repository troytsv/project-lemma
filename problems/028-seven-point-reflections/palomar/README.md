# Reflections and Erasures for Seven Progression-Free Integers

For seven integers containing no nonconstant three-term arithmetic progression, the image of 2a − b on all ordered pairs has size at least 33. Two families attain equality. The smallest image after deleting one point distinguishes them, and only one family loses at most six values under every deletion.

The sharp minimum, its equality cases, the minimum after one deletion from an extremizer and the exceptional family for loss below seven.

- [sharp_minimum](Lemma028Comparator/Challenge.lean) — There are at least 33 values. Equality holds precisely for translates of nonzero integral dilates of {0, 1, 3, 4, 9, 10, 12} or {0, 1, 3, 7, 9, 10, 12}.
- [joint_minimum_profile](Lemma028Comparator/Challenge.lean) — With at most 33 values the set belongs to the first family with minimum remaining count 27 or the second with minimum remaining count 26. Both start at 33.
- [loss_exception](Lemma028Comparator/Challenge.lean) — Every single deletion loses fewer than seven values exactly for translates of nonzero integral dilates of {0, 1, 3, 4, 9, 10, 12}.

[Challenge](Lemma028Comparator/Challenge.lean) states the results with intentional proof holes. [Solution](Lemma028Comparator/Solution.lean) supplies their proofs from the [released development](https://github.com/troytsv/project-lemma/tree/30812d05146a6f4e7356e2954e2e74c8c767db99/problems/028-seven-point-reflections/formal).

The image includes diagonal pairs. Deleting a point removes it from both inputs. The selected statements omit the full erasure bounds for larger starting images and the two-step results.

[Paper and verification record](https://troytsv.github.io/project-lemma/papers/028/) · [Provenance](formalization.yaml)
