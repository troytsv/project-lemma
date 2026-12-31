# Which compact representation fails?

**Comparison on 31 December 2026.** The [paper](paper/paper.pdf) gives a counterexample to the box conjecture as printed in the journal. It does not assert historical priority for the example or for a disproof.

## Original statement

S. V. Konyagin and V. F. Lev, [Combinatorics and linear algebra of Freiman's isomorphism](https://doi.org/10.1112/S0025579300015709), *Mathematika* **47** (2000), 39–51, Definitions 1–2 and §5.2, p. 49, Conjecture 2.

The distinction between the two questions on p. 49 matters. The rank-dependent one in §5.2 allows **any** size $n$. It asks for an integer model in $r$ coordinates, each in an inclusive interval $[0,2^{\ell_i}]$, where the exponents are nonnegative integers and their sum is at most $n-r-1$. Here $r$ is the largest affine dimension attainable by a Freiman-isomorphic copy. A cheap competing placement need not itself have full dimension. Pair sums use repeated indices and equality must hold in both directions. The [formal statement](Statement.lean) allows arbitrary coordinate orders.

The separate interval conjecture in §5.1 is printed without a size cutoff. [Croot and Lev, Problem 7.15](https://math.haifa.ac.il/seva/Papers/Montpr.pdf#page=28) impose $n\ge7$ and give the reason for that restriction. [Zhang, p. 2](https://arxiv.org/pdf/2609.08915v2#page=2) discusses this later formulation. Our lower bound of four on total exponent cost leaves that question open. In particular a single interval of width 16 can hold the original six integers.

## Earlier representations

* D. J. Grynkiewicz's [chapter on compact representations](https://doi.org/10.1007/978-3-319-00416-7_20) is relevant to the history of the problem. The full chapter was unavailable for this comparison. Its abstract cannot settle which precise cases it covers.
* The representations displayed by [Walk and Jung, p. 3](https://arxiv.org/pdf/1312.2222v2#page=3) and [Walk, Jung and Pfander, equation (18) and Appendix D](https://arxiv.org/pdf/1409.6874v2#page=6) use scalar integer coordinates. A bound on the resulting diameter does not imply this multivariate budget.
* E. Zhang, [Sharp order-preserving integer models for short additive equalities](https://arxiv.org/pdf/2609.08915v2#page=16), §8, treats 1,305 ordered six-letter patterns at order two. The three relations here are independent, since labels 3, 0 and 16 appear in just one each. Our example belongs to the 697 patterns with relation rank three. Relation rank counts equations. The affine dimension of the example is two. Zhang requires an increasing scalar realization. A lower bound under that restriction alone cannot exclude a cheaper placement in which labels can change order.

## Scope of the obstruction

The three midpoint conditions force every integer coordinate of diameter at most two to be constant. With budget three, the one remaining coordinate has at most 17 possible pair sums. The same 18 distinct sums persist on the original six labels after further points are adjoined. For every $n\ge6$ the resulting example has rank $n-4$. Thus imposing a larger minimum size alone cannot restore the conjecture. This family does not give counterexamples with bounded rank and unbounded size.

Searches for work on compact representatives, box dimensions, Freiman isomorphism classes, integer models and ordered profiles turned up no accessible earlier proof of this obstruction. The comparison is limited to the sources inspected. See the [verification record](PUBLICATION.md) for exactly which statements are machine-checked.
