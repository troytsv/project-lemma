# Longest Zebra Paths on Six-Row Boards

[Paper](paper/paper.pdf) · [Version 1.0.4](https://github.com/troytsv/project-lemma/releases/tag/six-row-zebra-paths-v1.0.4) · [Interactive paths](https://troytsv.github.io/project-lemma/papers/024/walkthrough.html) · [How the construction works](GUIDE.md) · [Build a path](paths/README.md) · [Formal statements](Statement.lean) · [Verification](formal/VERIFICATION.md)

How many squares can a zebra visit without returning to a square? A zebra changes its two coordinates by 2 and 3 in either order. On a board with six rows and $n$ columns, the endpoints are free and geometric crossings are allowed.

For **every width from 14 onward**, the minimum number of unvisited squares is four when $n$ is 2 modulo 4, and three otherwise. At width 13 this rule would give 75 visits. [Table 1](paper/paper.pdf#page=1) gives the maximum of 74, so the threshold is sharp.

| Width | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Maximum visits | 0 | 1 | 1 | 2 | 5 | 26 | 31 | 36 | 41 | 48 | 56 | 62 | 68 | 74 |

Every shorter length occurs. Transposing the board preserves the answer.

* **A forced jump.** For widths 10, 14, 18, … mark the middle rows and the squares of the second and fifth rows in columns 2 and 3 modulo 4, counting columns from zero. Every longest path makes exactly one jump between two marked squares, from visit $3n-2$ to visit $3n-1$.
* **Many optimal paths.** For $n\ge20$, put $q=\lfloor(n-20)/12\rfloor$. A single choice of endpoints and omitted squares supports at least $136^q$ different longest paths. At width 56 this gives 2,515,456 paths visiting 333 squares apiece.

The proof builds on the path definition from [Paper 009](https://troytsv.github.io/project-lemma/papers/009/). That paper treats four different rectangles. The starting example here improves Kumar’s 116-square path on the 6 × 20 board to 117. See [sources and scope](PRIORITY.md) and [publication record](PUBLICATION.md).
