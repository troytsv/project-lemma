# The Maximum Order of a Pair Covering with Fifteen Blocks

[Paper, v1.0.1](paper/paper.pdf) · [Exact statements](Statement.lean) · [Reproduction guide](checks/README.md) · [Prior work](PRIORITY.md) · [Verification record](PUBLICATION.md)

**Fifteen groups of at most 26 people can bring every pair of 86 people together. With 87 people it takes sixteen groups.** If one group can hold 27 and another only 25, fifteen groups suffice for 87 people on exactly the same 390 places.

## The maximum for every capacity

Write $N(k)$ for the most points that can be covered in pairs by fifteen blocks, each holding at most $k$ points. A point may belong to several blocks. Empty or repeated blocks are allowed.

For $k\ge2$, put $a=\lfloor 5k/24\rfloor$. Then

$$N(k)=\max\{3k+\lfloor9a/5\rfloor,\ 4k-3(a+1)\}$$

except at $k=26$, where the formula gives 87 and **the answer is 86**. At capacities zero and one the answer is one. The formula from [Paper 022, Theorem 1](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.4) therefore starts its uninterrupted run at 27. [Page 1](paper/paper.pdf#page=1) lists the small values.

| Capacity | Maximum with fifteen blocks | First order requiring sixteen | Fifteen blocks after moving one place |
| ---: | ---: | ---: | --- |
| 17 | 56 | 57 | One of size 18, one of 16 and thirteen of 17 |
| 26 | 86 | 87 | One of size 27, one of 25 and thirteen of 26 |

For the third column the covering numbers with distinct blocks of the prescribed size are $C(57,17,2)=C(87,26,2)=16$.

## Why 87 is the hard case

Record which blocks contain each point. Two points meet exactly when their lists share a block. A 57-point covering needs at least 30 points with lists of length four. [Theorem 4](paper/paper.pdf#page=2) allows at most nine such lists here. If a particular list occurs $s$ times, its four blocks contain at least $57+3s$ places in use. The four blocks have only 68 places, so $s\le3$. Nine lists can account for only 27 points. This rules out 57.

At 87 points the same calculation needs 45, and nine lists used five times each would give exactly 45. [Pages 3–4](paper/paper.pdf#page=3) explain why the remaining 42 points cannot fit. [Page 6](paper/paper.pdf#page=6) gives the coverings when one place can move.

The structural result also works for real weights. At total weight at least $87/26$ times the capacity, eight of the four-element lists form part of a three-by-three grid. The only possible ninth list is forced by those eight. At ratio $77/23$ it must intersect every list in use. Above that ratio it must itself be in use. [Page 7](paper/paper.pdf#page=7) shows why the distinction matters.

## Checking the result

From this directory, with Python 3.10 or later, run

```sh
python3 -B checks/designs.py
python3 -B checks/quints.py
```

The first script checks the constructions as blocks of points. The second reproduces the last case of the proof by exact elimination. [Table 5 on page 15](paper/paper.pdf#page=15) lists the surviving cases at each step. The [Lean proof](checks/README.md) works directly from sets and their intersections.

The [statement for every capacity from thirteen onward](formal/Spectrum78.lean) and both sixteen-block minima use no earlier exclusions. For the full list, the theorem `complete` takes the exclusions from [Paper 002, Theorem 1](https://github.com/troytsv/project-lemma/releases/tag/cover-40-12-2-v2.0.4) and [Paper 027, Theorem 1](https://github.com/troytsv/project-lemma/releases/tag/cover-23-7-2-v1.0.0) as explicit premises. The [proof guide](checks/README.md#the-two-earlier-exclusions) identifies the corresponding statements and verification records.
