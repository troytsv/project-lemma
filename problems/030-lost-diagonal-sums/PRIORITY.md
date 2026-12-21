# Earlier work and the scope of Paper 030

Checked 21 December 2026 for version 1.0.0. The [paper, Section 10](paper/paper.pdf#page=8) gives the main comparisons with proofs. Historical priority remains open to correction.

## Which quantity is bounded?

For $A,B\subseteq\mathbb F_p$ put $U=A\cup B$. Omit representations $a+b$ with $a=b$, and call the resulting set of sums $T$. We bound the **actual loss** $e=|A+B|-|T|$ in terms of $p-|U|$. The two sets can be equal, distinct of the same size, nested or incomparable. No assumption of criticality is made.

* [Lev, Propositions 3.1 and 3.2, pp. 187–189](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.485.pdf#page=7) already isolates the lost doubles and uses the union and intersection. For odd $p$ let $C$ be the common elements whose doubles disappear. The restricted sum of $U$ and $C$ misses every double of $C$. When $e>0$, [Wang, Corollary 1.2](https://arxiv.org/pdf/2612.06900v1#page=2) gives $|U|+2e\le p+3$.
* For $e\ge5$ and $U\ne C$, [Alon, Nathanson and Ruzsa](https://doi.org/10.1006/jnth.1996.0029) first give $|U|+2e\le p+2$. Attaining $p+2$ forces a critical pair $(U,C)$ in the interior range of [Zhang and Li, Theorem 1.1 and Table 1](https://arxiv.org/pdf/2609.23343v1#page=4). With at least five points the smaller set in each eligible row contains three successive terms of a progression. This is impossible for $C$. The resulting bound $p+1$ still leaves one case above our bound. That case could have restricted size one above the mixed minimum. Their theorem requires distinct sets.
* [Li, Li and Yuan, Section 4, Example 4.1](https://arxiv.org/pdf/2609.14544v1#page=8) explicitly count diagonal losses and give the example $(\{0,1,3,7,8,9,11\},\{0,1,3,9\})$ at 13. It has four losses and six unused residues. The same pair is obtained by multiplying both sets in [Li, Long and Liang, Example 2.3](https://arxiv.org/pdf/2609.10148v4#page=4) by seven. Their Lemma 3.3 and Theorem 4.8 use the reflection obstruction in an endpoint argument. Version 4 is cited for provenance. The [withdrawal notice](https://arxiv.org/abs/2609.10148v5) is dated 3 December 2026. The proof here uses none of their assertions.

The new argument counts simultaneous steps $d,2d,3d$. For $e\ge4$ it gives $3e(e-1)<(e+3)(p-|U|)$. It resolves the small cases separately. For $e\ge5$ the best constant in $p-|U|\ge 2e$ is two. Equality gives three **ordered** pairs under a common invertible affine map, all at 19. For $p\ge5$ we also have $|U|+2e\le p+2$ without a lower bound on $e$. Table 4 covers every excess over $p$ with at least three losses.

## From reflections to pairs and back

For a progression-free $C$ write $R=\{2x-y:x,y\in C\}$. The diagonal is included. The off-diagonal outputs avoid $U$ for the centres of any pair. Conversely, at an odd prime one can take $(\mathbb F_p\setminus(R\setminus C),C)$ to realize every such $C$ with exactly those outputs outside the union. Thus the inequality for five or more losses is equivalent to $|R|\ge3|C|$ for five or more points. The exact equality case in the reflection problem was already known at size six.

| Earlier edition | Relationship |
| --- | --- |
| [003 v1.0.5](https://github.com/troytsv/project-lemma/releases/tag/four-point-restricted-sums-v1.0.5) | Four-point expansion at primes at least 17. The exceptional four-point inputs used here occur at 11 and 13. |
| [004 v2.0.6](https://github.com/troytsv/project-lemma/releases/tag/sparse-critical-sumsets-v2.0.6) | At least 16 reflections for five points, at least 17 for primes at least 19, and the bound $3n$ above an absolute prime cutoff for $n\ge5$. Paper 030 removes that cutoff and identifies all equality cases across sizes. The more precise five-point count at large primes remains useful. |
| [019 v2.0.5](https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v2.0.5) | The complete minimum and equality cases at size six, including the orbit of $\{0,1,3,12,14,15\}$ at 19. Paper 030 gives a separate proof of the part it needs. |
| [028 v1.0.0](https://github.com/troytsv/project-lemma/releases/tag/seven-point-reflections-v1.0.0) | Seven integers and erasures. A reduction modulo a prime may introduce progressions and identify distinct outputs. |

For context, [Fiz Pontiveros, Theorem 1.3](https://arxiv.org/pdf/1203.2659v2) concerns sums of dilates under a density hypothesis. [Csajbók and Nagy, Definition 1.1](https://arxiv.org/pdf/2606.30186v1) study complete avoiding sets, where the off-diagonal outputs cover the complement. A qualitative superlinear bound for the present reflection problem follows from [Petridis, Theorem 1.1](https://arxiv.org/pdf/1101.3507v3) and [Henriot, Theorem 3](https://arxiv.org/pdf/1308.5248). If $|R|\le K|C|$, apply Plünnecke’s inequality with base $\{2x:x\in C\}$, increment $-C$ and two increments to get $|C+C|\le K^2|C|$. Henriot then bounds the size of a progression-free set in terms of $K$. This does not give the sharp all-size threshold or equality statement.

## The endpoint application

Theorem 6 assumes $k=|A|$, $n=|B|\ge3$ and $|T|\le k+n-2$. The aim is $|A+B|\le p-2$. The paper proves it directly in three ranges.

For distinct inputs the first two ranges also follow by sorting the sizes and applying the mixed lower bound, [Károlyi’s equal-size result](https://doi.org/10.1016/j.jcta.2008.08.005) and Zhang and Li. Section 10 includes the exceptional rows and swapped sizes. The same comparison works for the third range. Indeed, if $2k+3n+9\le2p$ and at least $p-1$ ordinary sums occur, we need $e\ge p+1-k-n\ge(n+11)/2$. Since $e\le\min(k,n)$, both sizes are at least 11 and $k+n\le p-10$. In that interior range either no critical pair exists or the table gives at most $k+n+1$ ordinary sums.

The case $A=B$ is outside that table. In the first two ranges the interval maximum of 20 at length 70 in [Gasarch, Glenn and Kruskal, Table 1](https://www.cs.umd.edu/~gasarch/papers/3apI.pdf#page=33) rules out a failure above 34 by averaging over cyclic starts. For the smaller primes the paper explains the use of the cyclic maxima and the earlier six-point result at 19. [The direct check](checks/physical.py) computes the small cyclic maxima independently. The endpoint alone is a weaker target than the arbitrary-pair bound.

## Search scope

The comparison included journal and preprint versions, author and title searches, citations, [Hexagon](https://hexagonmath.org/), [Palomar](https://palomar-registry.org/) and public formal work. Search terms included restricted sumsets, restricted set addition, lost doubles, inverse Erdős–Heilbronn, progression-free sets, sums of dilates and additive energy. Two nearby records illustrate why the exact hypotheses matter.

* The [formal counterexample modulo 11](https://github.com/lefttosolve2/open-math-agents/pull/30548) concerns a structural claim about distinct sets. The sizes 4 and 5 give nine ordinary and seven restricted sums. The loss is two. Neither orientation meets a range of Theorem 6.
* The [bounded-degree relation results](https://github.com/wispiANt/lean-proofs/tree/38dfb4d5dec3960c6a50c0420716fc4e7ffa76b1/restricted-sumsets-critical-line) compare the restricted size to a bound based on the input sizes and the prime, allowing more general deleted relations. Here the reference size is the actual ordinary sumset and the forbidden pairs form the diagonal.

We found no prior result giving the sharp loss bound with this generality and equality classification. Neither a catalogue search nor a Lean proof establishes historical priority.
