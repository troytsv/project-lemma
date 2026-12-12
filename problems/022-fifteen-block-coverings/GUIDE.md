# Why the 91st point needs another block

Each point has a **type**, the labels of the blocks containing it. Two points occur together precisely when their types intersect. There can be many points with the same type.

## Build 90 points

Use the nine points of a three-by-three grid, with arithmetic modulo three. Label its twelve lines by the level sets of $x,y,x+y,x-y$. Add three extra labels $X,Y,Z$.

* For each grid point take six copies of the four lines through it. This supplies 54 points.
* For each of four directions and each choice of one omitted extra label, take three copies of the three parallel lines and the two remaining extra labels. This supplies 36 points.

Two grid points share a line. Every grid point meets each parallel class. Two pairs of the three extra labels always intersect. A line carries $3\cdot6+9=27$ points and each extra label carries 24. [Page 2](paper/paper.pdf#page=2) draws the four lines through one point.

## Rule out 91

Every point would need at least four labels, since three blocks cover at most 81 points. If $x$ points have the same four labels, the corresponding blocks require at least $91+3x$ places. They have only 108. Thus $x\le5$.

The main structural theorem limits the number of distinct four-label types to nine here. At most 45 points can use four places each. The other 46 need at least five each. That costs at least 410 places, but fifteen blocks hold only 405.

[Page 9](paper/paper.pdf#page=9) constructs 91 points with sixteen blocks. The step and remainder 11 supply 55 and 36 points. Smaller blocks can be padded to size 27 without losing any pair. The [example checker](checks/physical.py) reconstructs the blocks and checks all the pairs.

## Where the bound of nine comes from

Theorem 3 on [page 3](paper/paper.pdf#page=3) assumes positive weights, pairwise intersection including nonemptiness, load at most $93/4$ and total weight at least 78. Scale each multiplicity by $93/(4k)$. A point count larger than the formula gives $31v\ge104k$, exactly the density required.

The proof first reduces to at most fifteen types, preserving the load bounds and at least the original mass. The reduced family contains nine four-label types meeting each other in exactly one label. [Pages 4–6](paper/paper.pdf#page=4) explain why no extra four-label type can have survived in the original family. The appendices prove the reduced claim. The hardest case becomes the four small graphs on [page 21](paper/paper.pdf#page=21).

[Page 10](paper/paper.pdf#page=10) gives the finite star-colouring application. Its opening example shows why three two-edge stars can require three colours when edges shared across stars keep the same colour.
