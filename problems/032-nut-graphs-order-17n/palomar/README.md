# Sharp Degree Bounds for Nut Graphs of Order 17n with Two Vertex Orbits and Three Edge Orbits

Consider nut graphs of order 17n with exactly two vertex orbits and three edge orbits, for odd n ≥ 3. A divisibility criterion decides when seventeen equal cells can preserve both orbit partitions. For sufficiently large prime n relative to a prescribed degree bound, a second criterion decides existence without any cell assumption.

Existence with seventeen equal cells, followed by the maximum-degree test for unrestricted actions at large prime multipliers.

- [equal_cells](Lemma032Comparator/Challenge.lean) — The required partition into seventeen cells of size n exists for some such graph exactly when n is composite, n = 3, or at least one of 3, 4, 5, 7 and 13 divides n − 1.
- [arbitrary_actions](Lemma032Comparator/Challenge.lean) — For prime p > 17 with p > 2(2D + 1)¹⁷, a graph of the stated kind on 17p vertices with maximum degree at most D exists exactly when some divisor of p − 1 among 3, 4, 5, 7 and 13 has respective threshold 18, 20, 20, 24 or 26 at most D.

[Challenge](Lemma032Comparator/Challenge.lean) states the results with intentional proof holes. [Solution](Lemma032Comparator/Solution.lean) supplies their proofs from the [released development](https://github.com/troytsv/project-lemma/tree/8a49632481335685a95948568a1c5914ffa797fd/problems/032-nut-graphs-order-17n/formal).

Each cell lies in a vertex orbit. The subgroup permuting cells must realize all full-group vertex and edge orbits. The unrestricted statement requires p > 17 and p > 2(2D + 1)¹⁷. The separate minimum-degree-bound theorem with cells and the infinite families attaining the bounds are outside these claims.

[Paper and verification record](https://troytsv.github.io/project-lemma/papers/032/) · [Provenance](formalization.yaml)
