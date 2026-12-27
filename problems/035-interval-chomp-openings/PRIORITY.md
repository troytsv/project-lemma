# Relation to the literature

## Interval generators

Write the generating interval as $[a,2a-c]$, where $1\le c<a$. Increasing $a$ at fixed $c$ also increases the number $a-c+1$ of generators.

[García-Marco and Knauer (2018)](https://doi.org/10.5802/alco.16) give sufficient conditions for winning on several families. Their [Proposition 4.2 and discussion following Table 1](https://www.numdam.org/item/10.5802/alco.16.pdf#page=16) already give a first-player win when $a$ and $c$ are odd. [Conjecture 8.1](https://www.numdam.org/item/10.5802/alco.16.pdf#page=24) asks whether this parity condition characterizes first-player wins for each fixed offset once $a$ is sufficiently large.

[Project Lemma 005](https://github.com/troytsv/project-lemma/releases/tag/interval-semigroup-chomp-v1.0.5) settled twenty-two individual games from that table. [Project Lemma 026](https://github.com/troytsv/project-lemma/releases/tag/interval-chomp-counterexample-v1.0.4) disproved the conjecture at $c=6$. For odd $a\ge39$ it proved that $11a-8$ wins.

Theorem 1 here gives the entire set of winning openings simultaneously for all legal offsets with $4c\le a+3$. The original prediction is eventually correct exactly for the odd offsets and for two and four. For every even $c\ge6$ the even size immediately before this range gives the opposite winner from the eventual even column. The onset for the two parities together is sharp. Some individual progressions begin sooner. At six, $11a-8$ is the unique win for odd $a\ge15$. Theorem 2 determines when a reply can be chosen using the preceding move alone.

[Project Lemma 034](https://github.com/troytsv/project-lemma/releases/tag/number-chomp-v1.0.1) proves a complexity lower bound for the general problem with an explicit table of gaps. It places no such restriction on the generating interval. Here the formula leaves open the behavior of a fixed number of consecutive generators at arbitrarily large multiplicity.

## Scope of the comparison

Searches through 27 December 2026 included the references and citing works for García-Marco and Knauer, English and Spanish variants of Chomp on numerical semigroups and interval generators, and identifiers for the earlier preprints. The comparison included arXiv, OpenAlex, Hexagon, Palomar and Left to Solve. [Inmaculada Galván Martín’s 2026 thesis](https://riull.ull.es/xmlui/handle/915/47709), p. 43, mentions work on generalized arithmetic sequences omitted from the account. The scope of that work is unclear. The searches located no matching classification of all winning openings in this range. They cannot establish historical priority.
