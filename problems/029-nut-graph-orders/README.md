# Nut Graphs with Two Vertex Orbits and Three Edge Orbits at 66 Prescribed Orders

[Paper](paper/paper.pdf) · [Theorem statements](Statement.lean) · [Reproduction guide](checks/README.md) · [Prior work](PRIORITY.md) · [Verification record](PUBLICATION.md)

**Can a nut graph on 2,839 vertices have just two kinds of vertices and three kinds of undirected edges under all its symmetries?** Yes. In fact every one of the 66 orders listed by [Rozman and Šparl in Table 5](https://arxiv.org/html/2508.17842v2#S5.T5) admits such a graph.

Give each vertex a real weight so that its neighbours’ weights sum to zero. In a nut graph every solution is a multiple of one assignment with no zero entries. Vertices belong to the same orbit if some symmetry of the entire graph takes one to the other. The same rule applies to unordered edges.

## The first order

Take 17 points and the 136 ways to choose two of them. Give each point 135 labels and each pair four colours. A point label consists of two numbers in $\{1,2,3\}$ and a two-element subset of a separate six-element set.

- Join different points when their first numbers agree, their second numbers differ and their subsets are disjoint.
- Join two pairs when they share exactly one point and have different colours.
- Join each point to the pairs containing it, with every combination of labels.

There are $17\cdot135+136\cdot4=2839$ vertices. Give a point vertex weight $-1$ and a pair vertex weight $3$. At a point there are 192 neighbours of weight $-1$ and 64 of weight $3$. At a pair the counts are 270 and 90. Both sums vanish. Theorem 2 proves uniqueness up to scaling and determines **all** the symmetries. Even when both sides induce isomorphic graphs and the degrees agree, incidence distinguishes them.

Figure 1 on page 4 gives all the neighbours of two vertices in a 25-vertex example. Page 5 explains the 2,839-vertex graph. The tables on pages 2, 10 and 14 specify how to obtain each of the 66 orders.

## What the count includes

[The earlier family of order 19n](https://github.com/troytsv/project-lemma/releases/tag/nut-graphs-order-19n-v1.0.5) covers 15 entries. Another 22 use the published diagonal method with the factors in Table 3. We give 27 graphs on points and pairs, one on lines and quadratic forms and one with coupled coordinates. These last 29 graphs cannot be obtained by relabelling a graph from Construction 6 of Rozman and Šparl. Other graphs at the same orders could admit that construction.

The paper gives three infinite families of odd multiples of 17. It leaves open the full family and the conjecture for all nonprime orders at least nine. The assertion about odd composite orders through 150,000 additionally uses the earlier authors’ computation outside the literal list.

From this directory, run `python3 -B checks/verify.py` for the independent calculations. The [reproduction guide](checks/README.md) gives the separate Lean build and PDF checks.
