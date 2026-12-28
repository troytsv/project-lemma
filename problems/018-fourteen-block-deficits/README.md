# Problem 018 · Pair Coverings with Fourteen Blocks and the First Order Requiring Fifteen

Fourteen blocks of 90 points can cover every pair on **294 points**. Adding just one point makes a fifteenth block necessary. The paper gives the maximum order for every capacity k ≥ 7. Two published small cases establish six as the least threshold.

[Version 5.0.5 release](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v5.0.5) (28 December 2026) · [Paper](paper/paper.pdf) · [Worked example](GUIDE.md) · [Lean statements](Statement.lean) · [Reproduce the checks](formal/VERIFICATION.md) · [Sources and prior results](solution/PRIORITY.md) · [Version history](PUBLICATION.md) · [Citation](CITATION.cff)

For the next block count, see [Pair Coverings with Fifteen Blocks](../022-fifteen-block-coverings/README.md).

## How many points fit?

Let $N_{14}(k)$ be the largest number of points whose pairs are covered by at most fourteen blocks of size at most $k$. To compute $T(k)$, round $23k/7$ down. Subtract one more point if the remainder of $k$ on division by 21 is in $\{1,2,6,7,11,14,15,18,19\}$.

* **Every $k\ge7$** satisfies $N_{14}(k)=T(k)$. The [proof on labelled points](formal/Mills018/Completion/Physical27.lean) resolves the thirteen capacities left by [version 4](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v4.0.1).
* **Six is the least threshold** using the published values $C(16,5,2)=C(19,6,2)=15$. The [Lean implication](formal/Mills018/Completion/Historical.lean) takes both values as hypotheses. They are recorded by [Gordon and Stinson, Theorem 1.31(11)(d,e)](https://dmgordon.org/papers/hcd.pdf#page=4).

## When do we need fifteen blocks?

Write $C(v,k,2)$ for the minimum number of blocks of size **exactly** $k$ covering every pair on $v$ points. For $k\ge13$ and $13k/4<v\le10k/3$, the answer is 14 if $v\le T(k)$ and 15 otherwise. At $k=16$ the only order in the interval is 53. It requires [fifteen blocks](checks/fifteen-blocks.json). Among all orders $v\ge k$, the first requiring fifteen blocks is $T(k)+1$. Both [the interval and the first order](formal/Mills018/Completion/Transition.lean) are proved in Lean without the two historical hypotheses. The interval gives a guaranteed range. It need not end at the last order that fifteen blocks can cover.

## Why the rounding works

[Problem 001](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.0) gives the fractional ceiling. [Problem 017](https://github.com/troytsv/project-lemma/releases/tag/mills-14-extremizers-v1.0.0) identifies the patterns at equality. This paper shows that the same fourteen patterns already occur whenever $27v\ge88k$ in a covering with at least two points and at most fourteen blocks of capacity $k$. They let us count extra intersections modulo three and rule out the extra point in exactly nine classes.

The [independent checker](checks/transition.py) reconstructs the blocks and the two exceptional constructions at capacities 16 and 25. It uses the same designs as the proof.
