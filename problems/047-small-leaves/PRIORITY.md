# Divisibility, existence and maximality

The [paper](paper/paper.pdf) asks when divisibility alone guarantees a sum of block boundaries with **nonnegative integer** coefficients. The threshold is a universal guarantee for small total weight. Particular larger tables can still decompose. This comparison records the results used for context as of 31 December 2026. It makes no claim to historical priority.

## Which kind of completion?

For $t$-sets on at least $2t+1$ points, integral coefficients of either sign exist under the same divisibility tests. See R. M. Wilson, *A diagonal form for the incidence matrices of t-subsets vs. k-subsets*, European Journal of Combinatorics **11** (1990), 609–615, Theorem 3. The consecutive-size case used for comparison has a direct proof in [Cui, Feng, Liu, Xu, Yu and Zhao, Lemma 4.2](https://arxiv.org/pdf/2612.48332v1#page=7). Their proof uses links and subtraction. The discussion following the lemma applies the divisibility conditions to packing leaves. Their [equation (8.1)](https://arxiv.org/pdf/2612.48332v1#page=28) allows removal of blocks.

Theorem 1 here supplies positive support at each subtraction when $m<t$, with no lower bound on the number of labels. When completing a packing we retain **every** given block. For an example of the difference, take the four blocks removed on page 3 and give them coefficient one each. Give $0124$ coefficient minus one. This represents the twelve uncovered triples exactly. No quadruple can be added.

## Recognition assumes existence

The minimum of the face weights on a block gives its multiplicity whenever a decomposition with $m\le t$ exists. For $m=t+1$ this test may already give a false positive. The four removed blocks on page 3 cover every face of $0124$ before the subtraction, although $0124$ is absent.

Uniqueness itself holds on a longer range. Subtract two decompositions of the same table and cancel common blocks. Counts on each smaller set vanish by counting containing faces. A nonzero difference would have support of size at least $2^{t+1}$ by [Frankl and Pach, Corollary 1](https://www.renyi.hu/~pfrankl/1983-4.pdf#page=1). Since at most $2m$ blocks can remain, there is at most one decomposition up to order when $m<2^t$.

## The top of the spectrum

For triples the gap is part of the known spectrum of maximal partial triple systems. [Rosa, §9, p. 16](https://actamath.savbb.sk/pdf/acta2302.pdf#page=8) gives the odd-order result and its attribution to Severn. See also [Colbourn, Rosa and Znám](https://doi.org/10.1007/BF01388482). The historical comparison here relies on the survey.

[Abdelmalek, Vander Meulen, Vander Meulen and Van Tuyl](https://arxiv.org/pdf/2010.04539v1#page=13) give the five triples used in the opening example. In the order $a,b,c,d,e,f,g$, substitute $1,6,4,2,7,5,3$. The triples become $123,367,345,147,256$. Their [Theorem 2.4](https://arxiv.org/pdf/2010.04539v1#page=4) relates the maximum independent set size to a design. In our setting a complete system already attains the maximum. See the [journal edition](https://doi.org/10.7151/dmgt.2400), pp. 771 and 783, for the theorem and the example. Theorem 3 here identifies the largest **incomplete** packing to which nothing can be added, for every strength in its stated range.

## The distinction at strength three

[Bao and Ji](https://arxiv.org/pdf/1401.2022v1#page=1) study optimal quadruple packings. On an order admitting a Steiner quadruple system the maximum is already attained. Here the question is how large a packing can be if it must leave a triple uncovered and still forbid every further quadruple. The gap below the maximum on these orders is three.
