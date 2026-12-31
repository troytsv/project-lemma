# Six integers and the compact Freiman model conjecture

**046 · [Article](https://troytsv.github.io/project-lemma/papers/046/) · [Paper](paper/paper.pdf) · [Verification](PUBLICATION.md) · [Citation](CITATION.cff)**

Can you replace six integers by six grid points in a small rectangle while keeping exactly the same equalities between pair sums?

Try the set $A=\\{0,3,4,5,10,16\\}$. Allow a summand to occur twice. Of the 21 unordered pairs, only three sums occur twice.

| Sum | First pair | Second pair |
| --- | --- | --- |
| 8 | $3+5$ | $4+4$ |
| 10 | $0+10$ | $5+5$ |
| 20 | $4+16$ | $10+10$ |

These midpoint relations can be kept on a grid with both coordinates in $[0,3]$. In increasing order of label, use

$$
(2,0),\ (0,1),\ (1,1),\ (2,1),\ (2,2),\ (3,3).
$$

Check each row of the table in the two coordinates. To check the converse, recover each label from its point by $x+5y-2$. Any extra equality of sums of points would force the same equality of labels.

## The cost of a coordinate

A coordinate in $[0,2^a]$ costs $a$, a nonnegative integer. The displayed model costs $2+2=4$. Three of its points span the plane and determine the remaining three in every model. The Freiman rank is therefore two. [Conjecture 2 of Konyagin and Lev](https://doi.org/10.1112/S0025579300015709) predicts a cost of at most $6-2-1=3$.

A coordinate of cost at most one is constant. To see why, follow the midpoints $4,5,10,4$ in order. If their values vary, some minimum and some maximum are each followed by a different value. Each must be the midpoint of two distinct integers between zero and two. Both would have to equal one.

Cost three can therefore leave only one varying coordinate. It supplies at most 17 pair sums, but the table leaves $21-3=18$ different sums to represent.

## Larger sets

Appending 33, then 67, then 135 and continuing with twice the current maximum plus one gives examples at every size $n\ge 6$. Each addition increases the rank by one and leaves the minimum cost at four. The new point alone uses a new coordinate with values zero and one. This coordinate is free.

The [source comparison](PRIORITY.md) explains the distinction from the single-interval problem. The [Lean proofs](formal/README.md) cover both the original obstruction and the entire family. The [finite checks](verification/README.md) include an injection that obeys all three midpoint equations but introduces a false equality.

[Contributions and licenses](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md) · Preprint `compact-freiman-v1.0.0` · 31 December 2026
