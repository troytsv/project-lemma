# Completing Steiner packings one link at a time

**049 · [Article](https://troytsv.github.io/project-lemma/papers/049/) · [Paper](paper/paper.pdf) · [Verification](PUBLICATION.md) · [Citation](CITATION.cff)**

A collection of blocks covers each set of $t$ points at most once. Can we cover all the remaining sets exactly once, keeping every original block and using the same points?

Take eleven four-point blocks on eight points. The [two packings in Figure 1](paper/paper.pdf#page=2) differ by one block. Both are three blocks short. For one we can write down all three additions. For the other the neighbors of a single vertex in a graph show why completion is impossible.

## When is the answer forced?

Let $2\le t<k$ and suppose the blocks all have size $k$. Measure the deficit $m$ by dividing the number of uncovered $t$-sets by $\binom{k}{t}$. Suppose $m$ is an integer between zero and $t$ and the order satisfies the [divisibility conditions in (1)](paper/paper.pdf#page=1) through rank $\min(m,t-1)$.

* If $m<t$, the completion exists and is unique.
* If $m=t$, there is still at most one completion. To decide existence, follow one chain of links. At each step keep the uncovered sets through a point selected by (2) and remove that point from them. Either we can stop early with a positive answer, or we reach a graph. Check whether the neighbors of any vertex of degree $k-t+1$ form a clique. The answer is independent of the allowed choices.

The key step recovers a block **avoiding** the point whose link we used. The [reader guide](GUIDE.md) works through the graph test, the return up the chain and a pair of examples on 64 points.

[Earlier work](PRIORITY.md) · [Lean statements](Statement.lean) · [Replay the proof](formal/README.md) · [Check the examples](verification/README.md) · [Contributions](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md)

Preprint `steiner-completion-v1.0.0` · 1 January 2027
