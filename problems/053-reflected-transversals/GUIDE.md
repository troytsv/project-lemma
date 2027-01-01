# Can four vertices look after all fifteen?

Place fifteen vertices around a circle, numbered 0 through 14. Join each vertex to the nearest three on either side. Choose some vertices so that **everyone has a chosen neighbor**. A chosen vertex still needs a neighbor. This last rule is what makes the problem *total domination*.

Try $0,3,7,10$. The first pair are neighbors and the last pair are neighbors. The gaps around the circle have lengths $3,4,3,5$. Every vertex between consecutive choices is at most two steps from one of them. Four choices work.

Could three suffice? Among three chosen vertices with no isolated one, some vertex must be adjacent to both others. Call it the middle vertex. All three lie within three steps of it on the circle. Everyone they can reach lies within six steps, so at most $1+2\cdot6=13$ vertices can have a chosen neighbor. Two are out of reach.

## What can you guarantee without seeing the graph?

Only assume that every vertex of a simple graph has at least six neighbors. For fifteen vertices, the new guarantee is four. The graph above shows why it cannot be three. For general $n$, [Corollary 2](paper/paper.pdf#page=1) gives

$$
\gamma_t(G)\le \frac{3821}{11466}n
=\left(\frac13-\frac1{11466}\right)n.
$$

Whenever the number of vertices is a positive multiple of three, the integer answer is at most $n/3-1$. That is why such a small change to the fraction can matter. The general coefficient need not be sharp. A stronger proposed bound is $4n/13$.

## Turn neighbors into rows

Write one row per vertex listing all its neighbors. Our job is to select columns that hit every row. In the circle example, the rows for 0 and 7 are disjoint. Row 3 contains 1 from the first and 4 from the second. Even in a single connected part of this incidence system the rows need not meet pairwise.

Now forget the circle. Keep $n$ available columns and $m$ rows, each with at least six entries. The minimum number of columns meeting all the rows is the *transversal number*. Repeated rows keep their separate labels.

Give every column weight $1/6$. Each row gets at least one unit in total. [Paper 042](https://troytsv.github.io/project-lemma/papers/042/) turns this fractional assignment into a bound on the number of whole columns needed. At $m=n$ the best of those estimates with these weights gives $1522n/4557$, just above one third. For fifteen vertices that allows five choices.

## Why reflect the weights?

Keep six entries in each row. Any choice that hits these shorter rows also works for the original rows. First take any column that hits at least six remaining rows and remove the rows it covers. Repeat until all columns hit at most five rows.

Look at the columns that hit exactly five. Keep their weights between 0 and $1/3$, leave the other weights alone and insist that every row still gets exactly one unit. If more of these weights lie strictly between the two endpoints than there are rows, their columns are linearly dependent. Move along a dependence until another weight reaches an endpoint.

Here is the useful symmetry. Replace each of the variable weights $x$ by $1/3-x$. Each row still has weight one because its old and new totals average to the original one. The total weight of all columns also stays put. Each change was counted exactly five times across the rows.

Every variable weight at an endpoint is now heavy on one side and zero on the other. Choose the side with more heavy columns. A row can meet at most three of them.

### A trap with five identical rows

Suppose all five remaining rows are $\{0,1,2,3,4,5\}$. Put $1/3$ on columns $0,1,2$ and zero on $3,4,5$. Reflection swaps the two triples. There are three heavy columns on either side, yet choosing any one already covers all five rows.

This is why [Section 4](paper/paper.pdf#page=4) extracts heavy columns with **disjoint** sets of rows. Each selected column accounts for five more rows and $1/3$ of the fractional mass. The other heavy columns keep their weights when we apply the earlier bound to what remains. In this example two weights of $1/3$ remain even though there are no rows left.

Combining the two counts gives $11466\tau\le2292n+1529m$. For a graph the number of rows is the number of vertices, so $m=n$ and $2292+1529=3821$.

[Try the eight numerical checks](verification/README.md) · [Compare the earlier estimates](PRIORITY.md) · [Follow the Lean proof](formal/README.md)
