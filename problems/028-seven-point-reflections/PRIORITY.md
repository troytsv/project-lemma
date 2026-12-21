# What was known about these examples?

**Scope checked 21 December 2026.** For one seven-element subset $A$ of the integers with no nonconstant three-term arithmetic progression, count $2a-b$ on all of $A\times A$. Removing a point deletes its row and column together. The [paper](paper/paper.pdf) determines the minimum over all diameters, the equality cases under signed integral changes of scale and translation, the exceptional family for losing seven values, the sharp two-step rule at the minimum and the optimal one-step bound for every initial upper bound.

## The two examples predate this paper

* [Erdős and Turán (1936), p. 262](https://www.renyi.hu/~p_erdos/1936-05.pdf#page=2), give $r_3(12)=6$ and $r_3(13)=7$. Their eight-element example in the first fourteen positive integers begins with $1+P$. Here $r_3(n)$ maximizes the **size** of a progression-free subset of an interval of length $n$.
* [Odlyzko and Stanley (January 1978), p. 1](https://www-math.mit.edu/~rstan/papers/od.pdf#page=1), display $P$ as the first seven terms of their $S(1)$. [Moy and Rolnick, p. 2](https://arxiv.org/pdf/1502.06013#page=2), call this sequence $S(0)$. Their [Definition 2.1](https://arxiv.org/pdf/1502.06013#page=4) uses forward coverage $2y-z$ with $z<y$. The present image includes the reverse order and the diagonal as well. [Rolnick, Conjecture 4.7](https://arxiv.org/pdf/1408.1940#page=24), asks about deleting terms of a dependent Stanley sequence while keeping the remaining sequence a dependent Stanley sequence.
* [Fausto A. C. Cariboni’s catalogue for OEIS A262347](https://oeis.org/A262347/a262347.txt), dated 19 February 2018, includes the following rows with maximum 13. The scores and erasures were recomputed from the sets here.

| Row before subtracting 1 | Reflection count | Best remaining count |
| --- | ---: | ---: |
| 1, 2, 4, 5, 10, 11, 13 | 33 | 27 |
| 1, 2, 4, 8, 10, 11, 13 | 33 | 26 |
| 1, 2, 4, 5, 10, 12, 13 | 35 | 27 |

[Direct checks](checks/check.py) recover these three and their reversals on the shortest interval. The third row shows why a shortest-interval result alone does not give the inverse theorem. The contribution concerns the classification and erasure bounds.

## Comparisons of theorems

| Earlier result | Relation to this problem |
| --- | --- |
| [Nathanson, O’Bryant, Orosz, Ruzsa and Silva, Theorem 2(iii)](https://arxiv.org/pdf/math/0701001#page=4) | For **three** progression-free integers the smallest image of the same form has size 8, attained by copies of $\{0,1,3\}$. |
| [Plagne and Tringali, Theorem 1](https://arxiv.org/pdf/1403.0934#page=4) and [Bukh, Theorem 2](https://arxiv.org/abs/0711.1610) | The first gives $3\lvert A\rvert-2=19$ in this case, attained by seven consecutive integers when progressions are allowed. The second gives asymptotic bounds for sums of dilates. |
| [Project Lemma 019, integer edition, Theorem 1](https://github.com/troytsv/project-lemma/blob/six-point-reflections-v1.0.0/problems/019-six-point-reflections/paper/paper.pdf) | Six progression-free integers have at least 26 reflections, with four equality types. This is an input to the case with one minority label on p. 3. Its proof is included here. |
| [Project Lemma 019, version 2.0.5, Theorem 3](https://hexagonmath.org/pdf/2612.04557v1#page=5) | On six progression-free points in the integers or a prime field, an initial bound of 27 permits a deletion leaving at most 21. Our theorems start from seven integers. |
| [Zhang and Li, Theorem 1.1 and Table 1](https://arxiv.org/pdf/2609.23343v1#page=4) | Concerns restricted sums of two distinct sets in a prime field. The present expression uses one set with different coefficients, no pair restriction and integer equality. |
| [Arithmetic progression saturation](https://arxiv.org/pdf/2401.06283#page=3) | Asks about covering points outside a progression-free set. The objectives here are a cardinality and its change upon an erasure. |

## Search limits

The search covered the coefficient pairs $(2,-1)$ and $(1,-2)$, including the notations $2A-A$ and $A-2A$, binary linear forms, sums of dilates, small images, restricted sumsets, progression-free and 3-free sets, unique representations, deletion, coverage, saturation, greedy sequences and the entries of the two sets. The notation $2A$ is ambiguous in searches since it can denote $A+A$. Here it means the dilate when used in $2A-A$.

Checks included primary articles and preprints, arXiv, OEIS, the project catalogue and indexed formal problems. The [Hexagon](https://hexagonmath.org/) search covered progression-free sets, reflections, restricted sumsets, sums of dilates and Stanley sequences, with separate title, abstract and author checks. The closest project entries concern four, five and six points. The four-point entry was visible by title in the registry search. [Left to Solve](https://lefttosolve.com/) searches included progression-free sets, sumsets, reflections, dilates and Stanley sequences. Broad matches for “3-free” and “sums of dilates” were sampled. Indexing, accessible full texts and variant terminology limit these checks.

We located no earlier theorem settling the seven-integer minimum with its equality cases or the sharp erasure bounds under the stated assumptions. Priority remains open to correction.
