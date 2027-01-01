# Earlier work on transversals and total domination

## Why balance matters

A graph gives one edge per vertex in its open-neighborhood hypergraph. The edges have labels, so the number of edges equals the number of vertices even if some neighborhoods coincide. This is the graph application of transversals described by [Thomassé and Yeo](https://doi.org/10.1007/s00493-007-2020-3).

For a simple graph on $n$ vertices of minimum degree at least six, the following estimates bound the size of a smallest total dominating set as a fraction of $n$. The comparison of fractions assumes $n>0$.

| Source | Coefficient |
| --- | ---: |
| [Henning and Yeo (2025)](https://doi.org/10.1016/j.ejc.2025.104201) | $946/2821$ |
| [Uyar, Theorem 1.1 (3)](https://aliuyar.dev/math/hypergraph-transversals-5-6-uniform/) | $56452/168777$ |
| [Paper 042, Theorem 1](https://github.com/troytsv/project-lemma/releases/tag/affine-cover-inequalities-v1.0.0) with uniform weights, best index | $1522/4557$ |
| [Paper 053, Corollary 2](paper/paper.pdf#page=1) | $3821/11466$ |

The first entry equals $4/13+6/217$. The graph conjecture discussed by Henning and Yeo asks for $4/13$. This paper does not attain it.

[Shan, Corollary 7.7](https://arxiv.org/pdf/2612.20621v2#page=63) already gives a strict bound below one third under an intersection hypothesis. In each component containing an edge, every two edges of the open-neighborhood hypergraph must meet. In the [fifteen-vertex example](GUIDE.md), the neighborhoods at 0 and 7 are disjoint, but both intersect the neighborhood at 3. They belong to the same component. The new estimate allows this situation.

## How the new estimate uses Paper 042

Paper 042 converts a fractional cover of mass $L$ on $m$ labels to a cover of size at most $a_r L+b_r m$. Here $r$ can be any integer at least four. For edges of size at least $h$, the uniform weights give $L=n/h$. Paper 053 first uses reflection to select disjoint columns. Only then does it use the affine estimate, on the remaining labels. The [proof sources](formal/LineProof.lean) include the affine estimate and its dependencies.

For six-element edges at $m=n$, the old and new coefficients are respectively $1/3+3/4557$ and $1/3-1/11466$. For minimum edge size five the corresponding comparison at balance is $55/147$ versus $19/51$. Uyar's Theorem 1.1 (2) gives $6983/18525$ in the latter setting.

## Which comparison holds away from balance?

With $h=6$, [equation (4)](paper/paper.pdf#page=2) compares with the old line at index six. Two other indices show why the choice matters. For $n>0$ let $x=m/n$. Substituting in (1) gives the following upper bounds on $\tau/n$.

| Estimate | Upper bound |
| --- | --- |
| Uniform weights, index five | $(80+69x)/441$ |
| Reflected weights | $(2292+1529x)/11466$ |
| Uniform weights, index seven | $(1742/1333)/6+(7589/65317)x$ |

Comparing the middle row with the first requires $x>4/5$ for a strict gain. Comparing with the last requires $x<273726/262331$, about $1.04344$. At $m=2n>0$ Uyar's six-uniform estimate is also stronger than the reflected one. Edge sizes above six may be reduced to six before applying a six-uniform bound.

These are comparisons with specific results. We make no claim of historical priority, an optimal universal coefficient or an exact covering number.
