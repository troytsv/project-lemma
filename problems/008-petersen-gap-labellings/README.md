# Gap-Vertex Labellings of Generalized Petersen Graphs with Odd Inner Step

Assign each vertex a label. At each vertex take the largest minus the smallest label among its neighbors. The vertex-gap number is the least number of available labels for which adjacent vertices have different gaps.

For odd k ≥ 3 and odd n ≥ 9k, the generalized Petersen graph P(n,k) has vertex-gap number three. For inner steps 3, 5 and 7 the same holds at **every** admissible odd order n > 2k. Sundarrajan and Murugan previously settled the even orders for odd steps and several overlapping families. The [full classification in Problem 016](../016-petersen-gap-conjecture/README.md) also covers the steps and orders outside these ranges. [Original paper](https://doi.org/10.61091/ars168-08) · [Priority review](solution/PRIORITY.md)

[Manuscript](paper/paper.pdf) · [Lean theorems](formal/Problem008.lean) · [Graph and gap definitions](formal/Physical.lean) · [Reproduction instructions](formal/VERIFICATION.md) · [Publication record](PUBLICATION.md)
