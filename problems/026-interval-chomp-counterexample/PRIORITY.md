# The interval Chomp conjecture and earlier work

Comparison dated 13 December 2026.

[García-Marco and Knauer, Conjecture 8.1, p. 393](https://www.numdam.org/article/ALCO_2018__1_3_371_0.pdf#page=24)
predict that for each fixed $c$ there is a threshold $a_c$ such that, for every
$a\ge a_c$, the first player wins on $\langle a,a+1,\ldots,2a-c\rangle$
exactly when $a$ and $c$ are both odd. For $c=6$, the opening $11a-8$ wins
for every odd $a\ge39$. These wins occur beyond any proposed threshold.
The separate question on the same page fixes $k$ in $\langle a,\ldots,a+k\rangle$.
Here $k=a-6$ varies.

## Earlier results

* [Proposition 4.2, p. 377](https://www.numdam.org/article/ALCO_2018__1_3_371_0.pdf#page=8)
  decides when opening at $a$ wins. It rules out that move in this family.
  [Section 6, pp. 386–388](https://www.numdam.org/article/ALCO_2018__1_3_371_0.pdf#page=17)
  encodes positions by a first missing element and a subset of gaps, and bounds the
  search for a winning opening on each fixed semigroup.
* [Paper 005, v1.0.2, Table 1, p. 2](https://github.com/troytsv/project-lemma/releases/tag/interval-semigroup-chomp-v1.0.2)
  gives winning openings 97 and 163 at offset six for $a=11$ and $13$,
  respectively. Both values of $a$ could lie below the conjectured threshold.
* [Casabella, D’Anna and García-Sánchez, §4, pp. 9–10](https://link.springer.com/content/pdf/10.1007/s00009-023-02550-8.pdf#page=9)
  describe unions by coordinatewise minima (Remark 4.1) and give inequalities
  for ideals of minimum zero (Lemma 4.3 and Theorem 4.4). Here the column heights
  record the least removed element in each residue class without translating the ideal.
* [Liang, §§3.4.1–3.4.2, pp. 15–17](https://arxiv.org/pdf/2608.13273v2#page=15)
  constructs candidate automata and checks outcome labels against legal moves
  in octal games. Here each admissible word receives exactly one label. The
  certificate checks the Chomp moves for every repetition count of the middle
  pair of columns, covering all odd widths from 39 onward.

## Limits of the search

[Galván Martín, Theorem 3.31, p. 39](https://riull.ull.es/xmlui/handle/915/47709)
gives a first-move bound for a fixed semigroup. Her
[conclusions, p. 43](https://riull.ull.es/xmlui/bitstream/915/47709/1/Introduccion%20a%20la%20teoria%20de%20juegos%20combinatorios%20y%20el%20chomp%20en%20semigrupos%20numericos.pdf#page=53)
mention work on generalized arithmetic sequences omitted from the thesis.
Its scope is unknown.

Searches of citing papers, English and Spanish sources on numerical semigroup
games, [Left to Solve](https://lefttosolve.com/api/problems?q=chomp&limit=12)
and [Palomar](https://data.palomar-registry.org/api/v1/results?q=chomp)
found no earlier disproof. Citation indexes are incomplete and the MathSciNet
citing list was unavailable. Historical priority remains uncertain.
