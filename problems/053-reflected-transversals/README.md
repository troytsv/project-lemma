# Reflected weights for transversals and total domination

**053 · [Article](https://troytsv.github.io/project-lemma/papers/053/) · [Paper](paper/paper.pdf) · [Verification](PUBLICATION.md) · [Citation](CITATION.cff)**

Suppose each vertex of a simple graph has at least six neighbors. How few vertices can you choose so that everyone, including each chosen vertex, has a chosen neighbor?

**Fewer than one third suffice** for every nonempty graph of this kind. The bound is $(1/3-1/11466)n$ for $n$ vertices. On fifteen vertices this guarantees four choices. For the [circle example](GUIDE.md) four is also the minimum.

## What changes in the proof?

Write each neighborhood as a row. A transversal is a choice of columns that hits every row. For $n$ columns and $m$ rows of size at least six, the paper proves

$$
11466\,\tau\le 2292n+1529m.
$$

[Paper 042](https://troytsv.github.io/project-lemma/papers/042/) converts fractional weights into a bound on the number of whole columns needed. We vary the weights on columns of one degree. Reflecting them about their initial value gives a choice of two solutions with the same total weight. The better side yields enough disjoint choices to improve the earlier uniform estimate at $m=n$. [Theorem 3](paper/paper.pdf#page=2) gives the comparison for every minimum row size from five onward.

The graph bound does not reach the conjectured $4n/13$. For a separate application to covering designs, the paper shows that at least 61 blocks of size 54 are needed to cover every 19-subset of a 60-point set.

[Earlier work](PRIORITY.md) · [Formal statements](Statement.lean) · [Replay the proof](formal/README.md) · [Check the examples](verification/README.md) · [Contributions](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md)

Preprint `reflected-transversals-v1.0.0` · 1 January 2027
