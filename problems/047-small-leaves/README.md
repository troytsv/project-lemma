# Small divisible leaves and the gap below a Steiner system

**047 · [Article](https://troytsv.github.io/project-lemma/papers/047/) · [Paper](paper/paper.pdf) · [Verification](PUBLICATION.md) · [Citation](CITATION.cff)**

A packing uses blocks of $t+1$ points. No $t$-set may appear twice. How close can such a packing get to covering everything and still have no legal next block?

## The last gap

Suppose a Steiner system $S(t,t+1,v)$ exists, with $t\ge2$ and $v\ge t+2$. Write $b=\binom{v}{t}/(t+1)$ for its number of blocks.

* Any packing fewer than $t$ blocks short can be completed while keeping every block.
* A packing exactly $t$ blocks short can already be maximal. Replace the $t+1$ blocks covering the faces of a missing block by that one block.

On eight points fourteen quadruples cover the triples exactly once. Every packing of twelve can be completed. Eleven can leave twelve uncovered triples without a single legal addition. [Try the exchange](GUIDE.md).

## Why completion works

The weights of the uncovered faces are zero or one. The [decomposition theorem](paper/paper.pdf#page=1) works with arbitrary nonnegative integer weights. For each set $I$ of at most $t$ points the weight of the faces containing $I$ must be divisible by $t+1-|I|$. When the total weight is $(t+1)m$ with $m<t$, these tests suffice. The proof finds one block supported on positive weights and then repeats the argument on the remainder.

At $m=t$ there are examples satisfying every test with an explicit signed solution and no possible first block. This distinction matters when repairing a packing by additions alone.

The [prior work](PRIORITY.md) covers the classical triple case, signed decompositions and uniqueness. The [Lean proof](formal/README.md) and [finite checks](verification/README.md) have separate roles.

[Contributions and licenses](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md) · Preprint `small-leaves-v1.0.0` · 31 December 2026
