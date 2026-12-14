# Problem 016 · The gap-vertex number of generalized Petersen graphs

The gap at a vertex is the largest minus the smallest label among its neighbours. The vertex-gap number is the least h for which labels from 0 to h−1 give adjacent vertices different gaps. For every generalized Petersen graph with positive step $k<n/2$, the vertex-gap number is four at $(3,1)$ and $(6,2)$, two for even $n$ and odd $k$, and three otherwise. This settles Sundarrajan and Murugan’s Conjecture 4.1. They proved the two-label classification and both exceptions. The uniform three-label construction supplies the remaining branch.

A three-colouring on cyclic indices gives a labelling with one entire layer at zero whenever the colours differ at jumps $1,k,3k$ or $1,k,3$. A modular multiplier supplies these colours over the infinite ranges. Four repeatable words treat step two, which also covers the diagonal $n=2k+1$ after interchanging the two layers. The Lean proof checks all three minima on the graph itself.

[Manuscript](paper/paper.pdf) · [Lean contracts](formal/theorem-contracts.json) · [Verification](formal/VERIFICATION.md) · [Graph checker](checks/verify.py) · [Prior work](solution/PRIORITY.md) · [Publication record](PUBLICATION.md) · [Citation](CITATION.cff)
