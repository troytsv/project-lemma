# Relation to the literature

Comparison on 21 December 2026. The searches covered regular nut graphs of odd order, prescribed degrees and orbit counts, nut graphs with two vertex orbits and three edge orbits, Conjecture 24, minimum degree, and counting nonisomorphic nut graphs. The search found no matching statement of the simultaneous degree law or the degree-six classification with these orbits. Search coverage is incomplete. No claim of first discovery rests on a negative search result.

- [Bašić, Fowler and Pisanski (2024)](https://doi.org/10.37236/12619) ask for existence without a degree restriction in Conjecture 24. Their conclusion on p. 34 specifically suggests studying regularity and prescribed degree. Their even-order and odd-family results have priority.
- [Bašić and Damnjanović (2026)](https://doi.org/10.1007/s10801-025-01492-6) vary the order to classify pairs of orbit counts. Fixing the pair and prescribing both order and degree changes the question.
- [Fowler et al. (2020), Theorem 7](https://eprints.whiterose.ac.uk/id/eprint/157831/1/EXISTENCE_OF_REGULAR_NUT_GRAPHSFowler.pdf#page=7) give every order from 12 onwards at degree six without the orbit conditions. With the two exact orbit counts imposed, the first odd order for degree six here is 27.
- [Rozman and Šparl (2026)](https://doi.org/10.7151/dmgt.2634) supply the odd-order decomposition, the valence condition, a general method with orbitals and extensive constructions. See [§§2–4 of the preprint](https://arxiv.org/html/2508.17842v2#S4). Their equality-of-indices mixed adjacency cannot produce the regular graphs at odd order, by the elementary counting argument in §2.1 here. This does not rule out all variants of their general method.
- Papers [006](https://github.com/troytsv/project-lemma/releases/tag/nut-graphs-order-19n-v1.0.5), [029](https://github.com/troytsv/project-lemma/releases/tag/nut-graph-orders-v1.0.0) and [032](https://github.com/troytsv/project-lemma/releases/tag/nut-graphs-order-17n-v1.0.0) are related earlier results. They treat odd multiples of nineteen, the literal 66 prescribed orders and degree bounds for multiples of seventeen with the stated partition or large-prime conditions. The problem here requires one common degree.

## Why we make no claim for bare density-one existence

The following comparison is an inference from Proposition 12 of Rozman and Šparl (preprint Proposition 4.2). We do not attribute its density wording to them. The regular proof is independent of this observation.

Fix an odd $h\ge5$, put $t=h-1$, take a prime $q\equiv1\bmod t$ and an odd $r\ge3$. On $\mathbb F_q\times\mathbb Z_r$ use the steps $\pm(u,1)$ as $u$ runs over the multiplicative subgroup of order $t/2$. Distinct positive steps have a difference generating the first coordinate, so the graph is connected. Translations, the subgroup multipliers and simultaneous negation give arc transitivity.

The adjacency matrix is nonsingular even if $q$ divides $r$. Over $\mathbb F_q$ its $q$th power is $(t/2)(Y^q+Y^{-q})$, where $Y$ shifts the last coordinate by one. The shifts commute, so this follows by taking their $q$th powers separately. The scalar is nonzero and $Y^{2q}$ has odd order, hence has no eigenvalue $-1$ in odd characteristic. This proves nonsingularity over the reals as well.

Their proposition takes $m=1$, $a=\kappa=t$, the trivial factor for $m$ and a factor of two with $t_0=t/2$ for $t$. The two valencies become $2t$ and 2. This gives order $hqr$. Choose finitely many primes $h\ge5$ whose multiples cover all but an arbitrarily small proportion of the odd orders. For each $h$, choose finitely many primes $q>h$ in the indicated progression whose multiples miss an arbitrarily small proportion of the odd multiples of $h$. Both choices follow by divergence of the corresponding reciprocal prime sums and the Chinese remainder theorem. The exclusions for $r<3$ are finite.

## Scope of the new work

The new results concern regularity, the least possible common degree, the exact odd-order criterion through degree eight, two recoverable steps giving quadratic lower bounds, and the limiting law of simultaneous prescriptions. The count is exact only with fixed auxiliary data in the indicated constructions. It gives no complete enumeration at a given order. A limiting proportion of one allows infinitely many exceptions. The regular proof establishes no unrestricted nonexistence result for Conjecture 24.
