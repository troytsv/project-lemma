# Lost diagonal sums and reflections in prime fields

Let e count sums lost from A + B when only unequal inputs are allowed in a field of prime order p. For e ≥ 5 at least 2e residues lie outside A ∪ B. A progression-free set of size m ≥ 5 gives at least 3m values of 2x − y. Both bounds have equality only at p = 19.

Two sharp inequalities with complete equality cases and a strict inequality for losses of four or more.

- [sharp_loss](Lemma030Comparator/Challenge.lean) — For e ≥ 5, |A ∪ B| + 2e ≤ p. Equality requires p = 19 and, up to a common invertible affine map and exchange, (A, B) = (S, V) or (V, V), where S = {0, 1, 3, 12, 14, 15} and V = S ∪ {17}. Both cases attain equality.
- [sharp_reflections](Lemma030Comparator/Challenge.lean) — For a set B of at least five elements with no nonconstant three-term progression, at least 3|B| distinct values 2x − y occur on B × B. Equality holds precisely for affine copies of {0, 1, 3, 12, 14, 15} modulo 19.
- [strict_loss](Lemma030Comparator/Challenge.lean) — Whenever e ≥ 4, the strict inequality 3e(e − 1) < (e + 3)(p − |A ∪ B|) holds.

[Challenge](Lemma030Comparator/Challenge.lean) states the results with intentional proof holes. [Solution](Lemma030Comparator/Solution.lean) supplies their proofs from the [released development](https://github.com/troytsv/project-lemma/tree/6e3977e9ad084b50800246c9a60ae8326c55e350/problems/030-lost-diagonal-sums/formal).

The loss counts distinct sums that disappear entirely. No criticality or distinctness condition is imposed on the two sets. The selected statements omit further consequences and separate examples below the sharp thresholds.

[Paper and verification record](https://troytsv.github.io/project-lemma/papers/030/) · [Provenance](formalization.yaml)
