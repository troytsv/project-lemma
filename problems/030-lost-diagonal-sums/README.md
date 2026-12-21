# Lost diagonal sums and reflections in prime fields

**How many sums can disappear when you forbid adding a residue to itself?** Take any two sets $A,B$ of residues modulo a prime $p$. If forbidding equal summands removes $e\ge5$ distinct sums, then **at least $2e$ residues belong to neither set**. The two sets may coincide.

[Preprint](paper/paper.pdf) · [Exact Lean statements](Statement.lean) · [Proof](formal/Sharp.lean) · [Reproduction guide](formal/README.md) · [Verification record](PUBLICATION.md) · [Prior work](PRIORITY.md)

## Six losses modulo 19

Let $S=\{0,1,3,12,14,15\}$ and add 17 to get $V$. Form $V+S$. Every residue appears. Forbid equal inputs and exactly six disappear.

| Equal input | 0 | 1 | 3 | 12 | 14 | 15 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Lost sum modulo 19 | 0 | 2 | 6 | 5 | 9 | 11 |

For instance, the only way to get 6 is $3+3$. To see this, subtract each member of $S$ from 6. The possible first summands are $6,5,3,13,11,10$, and only 3 belongs to $V$. There are twelve positions outside $V$, exactly twice the six losses.

The [first theorem](paper/paper.pdf#page=1) says that every equality example has this form. The ordered pair is $(S,V)$, $(V,S)$ or $(V,V)$ up to the **same** translation and nonzero scaling on both sets. Adding 17 to both sides creates no further loss, since $17+17=0+15$ modulo 19. With $(S,S)$ the same six sums disappear, but thirteen residues are unused.

## Why reflections appear

Call $x$ a centre when $x$ belongs to both sets and its double disappears. At an odd prime the centres form a set $C$ of size $e$. No three distinct centres can lie in arithmetic progression, since the two ends would add to the middle double.

Choose two distinct centres $x,y$. The reflection $2x-y$ must lie outside both inputs. Otherwise it could be paired with $y$ to make $2x$ after all. The problem is to count how many **different** positions these reflections force.

[Theorem 2](paper/paper.pdf#page=2) gives the equivalent answer. For any $n\ge5$ residues with no nonconstant three-term arithmetic progression, all reflections $2x-y$, **including** $x=y$, occupy at least $3n$ positions. Only copies of $S$ modulo 19 attain the bound. To see the reverse implication, keep the centres as the second input and take as the first input every residue except the reflections with $x\ne y$. Exactly the doubles of the centres disappear. The complement of the union now consists of exactly those excluded reflections.

The key count is on [page 3](paper/paper.pdf#page=3). When two reflections coincide, the difference between their second arguments doubles the difference between their first arguments. Draw steps of lengths $d$ and $2d$ on the centres. A shared endpoint forces a step of length $3d$. Keeping track of those steps limits the number of collisions. In fact for $e\ge4$ the number of unused residues is strictly greater than $3e(e-1)/(e+3)$, which improves the linear guarantee from nine losses onward.

## Why five losses?

Four losses can leave only six unused positions modulo 13. Take $B=\{0,1,3,9\}$ and $A=B\cup\{7,8,11\}$. [Li, Li and Yuan’s Example 4.1](https://arxiv.org/pdf/2609.14544v1#page=8) gives exactly this pair. It is also a rescaling of [Li, Long and Liang’s Example 2.3](https://arxiv.org/pdf/2609.10148v4#page=4). [Table 4](paper/paper.pdf#page=7) describes every violation with at least three losses, by the actual centres and the size of the union.

As an application, let $k=|A|$ and $n=|B|\ge3$. If there are at most $k+n-2$ sums with unequal inputs and $k+2n\le p+1$, then even allowing equal inputs misses at least two residues. This covers $A=B$ at $p=3n-1$. [Theorem 6](paper/paper.pdf#page=8) gives two further sufficient ranges. For distinct sets, the first two ranges also follow from Zhang and Li. The application and the sharp loss bound have [different precedents](PRIORITY.md).

[Paper 003](https://troytsv.github.io/project-lemma/papers/003/) treats four points. [Paper 004](https://troytsv.github.io/project-lemma/papers/004/) gives stronger five-point counts and a general result for sufficiently large primes. [Paper 019](https://troytsv.github.io/project-lemma/papers/019/) determines the exact six-point minimum at each prime. The argument here removes the prime cutoff in the general bound. It leaves room to improve the quantitative estimate at intermediate sizes. [Paper 028](https://troytsv.github.io/project-lemma/papers/028/) concerns seven **integers**, where the values do not wrap around.

[Contributions, p. 10](paper/paper.pdf#page=10) · [AI disclosure](../../AI_DISCLOSURE.md) · [Citation](CITATION.cff) · [Licensing](../../LICENSING.md)
