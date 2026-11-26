# Exact scaled cross-pair covers

For positive integers n, let X and Y have 16n and 20n elements. A block is a subset of their disjoint union and covers every cross pair it contains. The minimum number of blocks at capacity 12n is **nine when 3 divides n and ten otherwise**. With nine blocks, the minimum capacity is **12n when 3 divides n and 12n+1 otherwise**.

## Proof

Write a_i and b_i for the left and right side sizes. At capacity 12n, each block covers at most 36n² pairs. Eight blocks therefore miss some of the 320n² cross pairs. For nine blocks, complete coverage gives

```text
320n² ≤ Σ a_i b_i ≤ 324n² − Σ (b_i − 6n)².
```

Set d_i = b_i − 6n, so Σ d_i² ≤ 4n². Every pair of left sides has combined size at most 12n + √8 n < 16n by Cauchy–Schwarz. Individual left sides also have size at most 12n. Each right vertex must therefore occur in at least three blocks, since the left sides of its incident blocks cover X. Thus Σ b_i ≥ 60n and Σ d_i ≥ 6n. Cauchy–Schwarz gives (Σ d_i)² ≤ 9Σ d_i² ≤ 36n². Equality forces all d_i = 2n/3. This gives b_i = 20n/3 and, since equality also holds in the pair count, a_i = 16n/3 for every block. The divisions are possible only if 3 divides n. The equal pair count also means that every cross pair is covered exactly once.

If 3 divides n, partition each side into three equal parts and take all nine unions of one part from each side. For every n, two left parts of size 8n and five right parts of size 4n yield ten blocks. For the nine-block capacity claim, a smaller capacity than 12n would contradict the forced equality a_i+b_i=12n. Partitioning each side into three parts whose sizes differ by at most one gives capacity ceil(16n/3)+ceil(20n/3), which is 12n or 12n+1 as stated.

## A sufficient criterion for other grid sizes

Let the left and right sides have positive integer sizes A and B. Let positive integers r and s satisfy m=rs≥2, and put P=A/r+B/s. Assume A/r≤B/s and

```text
(r−1)P/2 + √[(r−1)(mP²/4−AB)] < A.
```

Then a cover by at most m blocks of capacity P exists exactly when r divides A and s divides B. Any such cover, padded to m blocks, has all side sizes A/r and B/s and covers every pair exactly once. In particular, if it exists, exactly m blocks are necessary.

For the lower bound, set d_i=b_i−P/2. Pair counting gives Σd_i²≤D=mP²/4−AB. For any t≤r−1, t left sides have total size at most tP/2+√(tD)<A by the assumed inequality. Each right vertex therefore occurs at least r times. Thus Σd_i≥rB−mP/2=m(B/s−A/r)/2≥0. This equals √(mD), the Cauchy–Schwarz upper bound. Equality forces b_i=B/s, a_i=A/r and exact coverage. Both side sizes are positive, so no padded empty block is possible. Equal partitions supply the converse. The criterion has a symmetric version exchanging the two sides.

## Literature checked

The [follow-up review](../../checkpoint3/NOVELTY.md) adds a prior formalized two-rectangle theorem for arbitrary sets under the same additive capacity rule. It also records which parts of the scaled claim remain candidates for originality.

Searches covered bounded biclique edge covers, small-perimeter discrete and geometric rectangle covers, MapReduce X2Y mapping schemas, and capacity-constrained Cartesian products and theta-joins. The direct match is the unit-input case of Afrati, Dolev, Korach, Sharma and Ullman's X2Y mapping schema problem. Their §2.2 defines the same coverage and additive capacity, §3.2 gives weighted problem hardness, and §10 gives general bounds. The reducer-count bound in Theorem 10.1 specializes to 2AB/q². The combinatorial capacity model predates this project. [Assignment Problems of Different-Sized Inputs in MapReduce](https://arxiv.org/pdf/1507.04461)

Koumarelas, Naskos and Gounaris give the standard q²/4 per-reducer cross-product bound in §3.1. When q=12n, this bound alone implies nine blocks and leaves the divisibility question open. Beame, Koutris and Suciu discuss the Cartesian-product grid for equal-sized inputs. [Binary Theta-Joins using MapReduce](https://ceur-ws.org/Vol-1133/paper-02.pdf) · [Communication Steps for Parallel Query Processing](https://homes.cs.washington.edu/~suciu/paper_cr.pdf)

Alon and Kleitman study the continuous counterpart using incidence counts and convexity. Their 1992 §3 discusses nonsquare rectangles, with exact cases at other ratios such as 4/3 for a 3×3 grid. For the 16:20 ratio, a continuous 3×3 grid already achieves side-sum 12n. It cannot enforce the discrete divisibility condition. The 1986 continuous work has a related proof method. [Covering a Square by Small Perimeter Rectangles](https://cris.tau.ac.il/en/publications/covering-a-square-by-small-perimeter-rectangles/) · [Partitioning a Rectangle into Small Perimeter Rectangles](https://www.cs.tau.ac.il/~nogaa/PDFS/Publications2/Partitioning%20a%20rectangle%20into%20small%20perimeter%20rectangles.pdf)

Gu studies the complete graph as the target and limits each bipartition side in the count problem. The target here is complete bipartite and the cap is on the sum of the side sizes. [A Note on Bounded Biclique Coverings of Complete Graphs](https://arxiv.org/abs/1511.02845)

These sources establish priority for the model and the basic area bound. The exact (16,20,12) calculation, its scaled divisibility condition and the sufficient criterion above were not located in the sources checked. Historical priority for those refinements remains undetermined.

## Independent finite checks

An exact-integer dynamic program checked n=1 through n=12. With initial state total deviation zero and square cost zero, it appended nine integer deviations, retained the least square cost for each sum, and discarded costs above 4n². The largest reachable sum was at least 6n exactly when 3 divided n. Exhaustive enumeration also confirmed that no two deviations within the square budget had sum at most −4n. Explicit enumeration of all cross pairs verified the 2×5 and balanced 3×3 grids for the same twelve scales and confirmed their stated capacities. The finite checks exercise the arithmetic relaxation and the constructions. The proof above supplies the universal result.
