# Longest Paths and Cycles of Consecutive Leapers on Thin Rectangles

**037 · [Read the article](paper/paper.pdf) · [Statements in Lean](Statement.lean)**

How many squares can a $(3,4)$-leaper visit on a ten by twelve board? Here is a path through 96 of the 120 squares. Follow the numbers from 1 to 96. Each jump changes one coordinate by three and the other by four.

```text
 ·  ·  · 76 45 56 29 84  5  ·  ·  ·
 ·  ·  ·  · 60 23 64 33 88  ·  · 41
 9 92  · 72 39 68 35 50 13 96 17  ·
46 57 28 85  4 81 48 77 44 55 30 83
75 22 63 32 87  2 79 42 59 26 53  6
20 61 24 51  8 93 16 73 40 65 34 89
71 38 67 10 91 14 95 18 69 36 49 12
86  3 80 47 58 27 54 31 82  1 78 43
 ·  ·  · 74 21 62 25 52  7  ·  ·  ·
 ·  · 94 19 70 37 66 11 90 15  ·  ·
```

The middle four rows are full. Only one jump stays inside them, from 48 to 49. There is a counting reason for both facts.

Every jump touches a middle row. Visiting fewer than 48 middle squares permits at most $2\cdot 47+1=95$ visits. Visiting all 48 requires a jump between two of them. Otherwise the middle visits would alternate with exterior visits and all 48 would have the same checkerboard colour. This necessary jump costs one of the possible exterior visits, giving the sharp bound $2\cdot 48=96$.

## How the maximum changes with the width

A path visits distinct squares. A cycle visits at least three squares and must also have a legal jump back to its first square. In both cases count that square once. For a $(3,4)$-leaper the first four widths give the following maxima.

| Board | Path | Cycle |
| --- | ---: | ---: |
| 10 × 10 | 78 | 76 |
| 10 × 11 | 87 | 86 |
| 10 × 12 | 96 | 94 |
| 10 × 13 | 104 | 102 |

Theorem 1 gives the exact counts for every $(r,r+1)$-leaper with $r\ge3$ on $(3r+1)\times n$ boards, $n\ge3r+1$. On nonsquares the cycle maximum is $2(r+1)n-2$. The path maximum reaches $2(r+1)n$ with three extra columns. Two suffice exactly for $r=3,4,5,6,8,10$. The square has separate formulas for odd and even $r$.

## Choosing a jump

With three or more extra columns one may prescribe any directed jump between squares in the middle $r+1$ rows and still attain the path maximum. Reversing that jump changes the required departure visit exactly when $(r+1)n$ is odd. On a $13\times19$ board, numbering coordinates from zero, the jump $(4,0)\to(8,5)$ leaves at visit 96. The reverse leaves at visit 94. On $13\times15$ a longest path has 150 visits but cannot use this jump in either direction.

On the square there are at least $2^{r^2}$ distinct sets of squares visited by longest cycles. For a suitable pair of fixed start and end squares the same lower bound holds for longest paths.

The [rectangular examples](checks/paths.txt) include the path above and all six exceptional sizes. The [square examples](checks/squares.txt) include both parities. See the [verification record](PUBLICATION.md) for the short checks and the clean Lean replay.

[Earlier work and scope](PRIORITY.md) · [Formal proof guide](formal/README.md)
