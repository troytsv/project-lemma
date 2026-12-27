# Earlier work on leaper paths and tours

The [paper](paper/paper.pdf) asks how many distinct squares a path or cycle can visit. The jumps have absolute coordinate differences $r$ and $r+1$ in either order. We fix the shorter side at $3r+1$, allow every width $n\ge 3r+1$ and take $r\ge3$. A path with $m$ visits makes $m-1$ jumps.

## Spanning circuits and shorter cycles

[Knuth, Theorem 2](https://arxiv.org/pdf/math/9411240#page=4) rules out a spanning circuit on every board here. Indeed, $2r+1<3r+1<4r+2$. His corner argument is an important predecessor of the counting in the paper. [Theorem 4](https://arxiv.org/pdf/math/9411240#page=8) constructs a tour of the larger square of side $4r+2$. Deleting rows from such a tour can leave many separate paths.

[Chia and Ong](https://doi.org/10.1016/j.dam.2004.11.008) also give obstructions to closed tours. For the exact ranges we use the statement in [Mohd Yusof, Ong and Wong, Theorem 2](https://www.mdpi.com/2227-7390/14/14/2601). For odd $r$, substitute $a=r$, $k=1$ and $l=(r+1)/2$ in part (iii). For even $r$, take $a=r$ and $t=r/2$ in part (iv). Both give height $3r+1$.

These obstructions leave the maximum length undetermined. For example, a $(3,4)$-leaper can visit exactly 76 of the 100 squares of a ten by ten board on a longest cycle. A longest path visits 78.

## Two ingredients

* [Beluhov, Lemma 2](https://arxiv.org/pdf/2104.13017#page=7) gives a Hamiltonian cycle in the one-dimensional projection at multiples of $2r+1$. We use the splice in that proof. To realize walks on the rectangle one must choose distinct intermediate squares and join the pieces without revisiting a square. [Beluhov's Theorem 1](https://arxiv.org/pdf/2104.13017#page=5) gives full tours with one dimension $4r(r+1)$ and the other sufficiently large.
* For the zebra, $r=2$, the [six-row argument](https://github.com/troytsv/project-lemma/blob/six-row-zebra-paths-v1.0.3/problems/024-six-row-zebra-paths/paper/paper.tex#L138) uses a vertex cover with equally many marked squares of each colour. [Paper 025, §2](https://github.com/troytsv/project-lemma/blob/seven-eight-zebra-paths-v1.0.3/problems/025-seven-eight-zebra-paths/paper/paper.tex#L146) gives the pattern for a cover containing both colours. It already forces the departure visit of the jump between marks when the bound is attained. Our construction realizes every permitted directed jump within the middle rows once $n\ge3r+4$. [Paper 025, Theorem 2](https://github.com/troytsv/project-lemma/blob/seven-eight-zebra-paths-v1.0.3/problems/025-seven-eight-zebra-paths/paper/paper.tex#L133) also uses switches to give distinct visited sets with fixed ordered endpoints. The switches on our squares work for both paths and cycles.

The restriction $r\ge3$ matters. A zebra can visit 48 squares on a seven by eight board, attaining the bound already one column beyond the square. At every step size in this paper, one extra column leaves a deficit of one.

## Comparing examples

Check the move set as well as the dimensions. In [Kumar, Figure 21, *Best Problems* 120](https://www.bestproblems.it/bppdf/BP120.pdf#page=27), the closed tour on a ten by twelve board permits straight jumps of five as well as $(3,4)$ jumps. For the $(3,4)$ moves alone we obtain maxima of 96 visits on a path and 94 on a cycle.

The contribution is the joint classification over the two integer parameters, the construction with a prescribed jump and the square results. We make no priority claim for individual boards or construction steps. The comparison as of 27 December 2026 draws on the cited papers and available problem literature. Coverage of older chess columns is incomplete.
