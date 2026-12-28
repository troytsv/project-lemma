# Sharp Degree Bounds for Nut Graphs of Order 17n with Two Vertex Orbits and Three Edge Orbits

[Paper](paper/paper.pdf) · [Theorem statements](Statement.lean) · [Reproduction guide](checks/README.md) · [Prior work](PRIORITY.md) · [Verification record](PUBLICATION.md)

**How few neighbours can the busiest vertex have?** Consider a graph on $17n$ vertices, with $n$ odd and at least three. We require two orbits of vertices and three orbits of undirected edges under all symmetries. We also require a nut graph. This means there is a way to give every vertex a nonzero real weight so that the weights of its neighbours sum to zero, and every solution of these equations is a multiple of this one.

First ask for seventeen cells of size $n$. Each cell must lie in one vertex orbit. The symmetries that permute the cells must still realize all the vertex and edge orbits. This is possible for every odd composite $n$, for $n=3$, and for exactly the remaining primes covered by the following table.

| Test for a prime $p=n>3$ | Maximum degree achieved |
| --- | ---: |
| $3$ divides $p-1$ | 18 |
| $4$ or $5$ divides $p-1$ | 20 |
| $7$ divides $p-1$ | 24 |
| $13$ divides $p-1$ | 26 |

For **prime $p>17$** the smallest applicable number is the minimum with cells. Without cells, for a given bound $D$, the table still decides whether maximum degree at most $D$ is possible when $p>2(2D+1)^{17}$. Each of the four numbers is the unrestricted minimum for infinitely many primes.

## Why the cell condition matters

Take $p=167$. None of the tests succeeds. No graph at this order with the required kernel and symmetries admits such a partition. Yet [Paper 029](https://github.com/troytsv/project-lemma/releases/tag/nut-graph-orders-v1.0.0) gives a graph on $17\cdot167=2839$ vertices. Its two vertex orbits have sizes 544 and 2,295.

At $p=239$ the only divisor in the table is seven, so the minimum with cells is 24. [Table 2](paper/paper.pdf#page=4) gives the graph using a triangle and the Heawood graph. [Figure 1](paper/paper.pdf#page=5) illustrates the step rule at a smaller prime and explains why interchanging the two parts requires reversing the index.

For any fixed $D$ there are infinitely many primes at which even allowing arbitrary symmetries cannot give a witness of maximum degree at most $D$. Whether every odd $n\ge3$ admits such a graph of order $17n$ without a degree bound or cells remains open in this paper, as does the wider conjecture of Bašić, Fowler and Pisanski.

From this directory run `python3 -B checks/verify.py` for the independent graph checks. See the [reproduction guide](checks/README.md) for the separate Lean and PDF checks.
