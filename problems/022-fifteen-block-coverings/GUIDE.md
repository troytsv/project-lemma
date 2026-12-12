# Why the 91st point needs another block

Each point has a **type**, the labels of the blocks containing it. Two points occur together precisely when their types intersect. There can be many points with the same type.

## Build 90 points

Use the nine points of a three-by-three grid, with arithmetic modulo three. Label its twelve lines by the level sets of $x,y,x+y,x-y$. Add three extra labels $X,Y,Z$.

* For each grid point take six copies of the four lines through it. This supplies 54 points.
* For each of four directions and each choice of one omitted extra label, take three copies of the three parallel lines and the two remaining extra labels. This supplies 36 points.

Two grid points share a line. Every grid point meets each parallel class. Two pairs of the three extra labels always intersect. A line carries $3\cdot6+9=27$ points and each extra label carries 24. [Page 2](paper/paper.pdf#page=2) draws the four lines through one point.

## Why the grid also describes equality

The fractional bound allows real weights. At load 24 per label, the largest total weight is 81. Start with five copies at each grid point. The remaining 36 units of weight go into an array with four rows for the parallel classes and three columns for the omitted extra label. Each line already carries 15, so its row adds 9. Each extra must miss 12 of the 36, so its column sums to 12.

Every nonnegative array with these margins works. A zero entry simply removes a type. Why must every optimum have this form? The proof recovers all four classes from the weighted sets. Take two classes as coordinates. Any two lines from different classes specify one point, since no two distinct points share two lines. The six remaining lines are exactly the six permutations of three symbols. This names the twelve lines, and numbering the three extras completes a single relabelling. [Theorem 2](paper/paper.pdf#page=2) shows the archived de Heer–Muir example. The [weight identity](formal/Transport22.lean) also covers missing types.

## Rule out 91

Every point would need at least four labels, since three blocks cover at most 81 points. If $x$ points have the same four labels, the corresponding blocks require at least $91+3x$ places. They have only 108. Thus $x\le5$.

The main structural theorem limits the number of distinct four-label types to nine here. At most 45 points can use four places each. The other 46 need at least five each. That costs at least 410 places, but fifteen blocks hold only 405.

[Page 9](paper/paper.pdf#page=9) constructs 91 points with sixteen blocks. The step and remainder 11 supply 55 and 36 points. Smaller blocks can be padded to size 27 without losing any pair. The [example checker](checks/physical.py) reconstructs the blocks and checks all the pairs.

## Where the bound of nine comes from

Theorem 3 on [page 3](paper/paper.pdf#page=3) assumes positive weights, pairwise intersection including nonemptiness, load at most $93/4$ and total weight at least 78. Scale each multiplicity by $93/(4k)$. A point count larger than the formula gives $31v\ge104k$, exactly the density required.

The proof first reduces to at most fifteen types, preserving the load bounds and at least the original mass. The reduced family contains nine four-label types meeting each other in exactly one label. [Pages 4–6](paper/paper.pdf#page=4) explain why no extra four-label type can have survived in the original family. The appendices prove the reduced claim. The hardest case becomes the four small graphs on [page 21](paper/paper.pdf#page=21).

[Page 10](paper/paper.pdf#page=10) gives the finite star-colouring application. Its opening example shows why three two-edge stars can require three colours when edges shared across stars keep the same colour.
