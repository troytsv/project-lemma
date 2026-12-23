# Regular Nut Graphs of Odd Order with Two Vertex Orbits and Three Edge Orbits

Among regular nut graphs with two vertex orbits and three edge orbits, the least possible degree for almost every odd order n is twice the least prime factor of n. For each fixed positive even degree d the limiting proportion of odd orders admitting that degree is 1 − 2φ(d)/d.

The typical least regular degree, the density for one prescribed degree, the exact classification through degree eight and a minimum-degree frequency at odd multiples of seventeen.

- [least_almost](Lemma033Comparator/Challenge.lean) — On a set of relative density one among odd n, the least attainable regular degree is twice the least prime factor of n.
- [degree_density](Lemma033Comparator/Challenge.lean) — For each fixed positive even d the odd orders admitting degree d have relative density 1 − 2φ(d)/d, where φ is Euler’s totient function.
- [through_eight](Lemma033Comparator/Challenge.lean) — For odd n and d ≤ 8, existence holds exactly when d = 6 and n = 3m for an odd composite m.
- [seventeen_minimum](Lemma033Comparator/Challenge.lean) — Among odd n, the proportion for which the least regular degree at order 17n is 34 tends to 384/1001.

[Challenge](Lemma033Comparator/Challenge.lean) states the results with intentional proof holes. [Solution](Lemma033Comparator/Solution.lean) supplies their proofs from the [released development](https://github.com/troytsv/project-lemma/tree/3cf1577a35c2fef83747850deab053aadf9336ac/problems/033-regular-nut-graphs-odd-order/formal).

Densities are taken among odd integers. In the last statement the odd integer is the multiplier of 17. The selected claims omit the paper’s joint degree laws and counts of nonisomorphic graphs.

[Paper and verification record](https://troytsv.github.io/project-lemma/papers/033/) · [Provenance](formalization.yaml)
