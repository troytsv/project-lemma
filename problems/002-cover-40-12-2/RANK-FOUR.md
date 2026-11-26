# Repeated rank-four types form a linear family of at most ten

A type is the set of block labels containing a point. Its multiplicity counts how many points have that exact set. In a fifteen-block cover of forty points, every type meets every other. If a type T has size four, the total load across its four coordinates is at most 48. Counting one meeting per point leaves eight units, three of which are used by each copy of T. Thus T occurs at most twice. When T occurs twice, the entire remaining allowance for intersections beyond one with points of other types is **two**.

## An auxiliary covering number is exactly ten

Let X and Y have sizes 16 and 20. A block uses at most 12 elements of their union and covers the cross pairs it contains. The least number of blocks covering every pair in X × Y is **10**.

For the upper bound, partition X into two octets and Y into five quartets. The unions of an octet and a quartet give ten blocks. For the lower bound, suppose nine suffice, adding empty blocks if necessary. Write aᵢ and bᵢ for the numbers of elements from X and Y in block i. By pair counting and capacity,

```text
320 ≤ Σ aᵢbᵢ ≤ Σ (12−bᵢ)bᵢ = 324 − Σ (bᵢ−6)².
```

The sum of squares is at most four. For a fixed y, let I be the blocks containing it and r their number. Their X-parts cover all sixteen elements of X. Since 2aᵢ ≤ 12−2(bᵢ−6) ≤ 13+(bᵢ−6)², summing gives 32 ≤ 13r+4. Thus every y occurs in at least three blocks. This requires at least 60 incidences from Y. For any integer d, d≤d², so Σ bᵢ ≤54+Σ(bᵢ−6)²≤58. This is a contradiction.

The [Lean proof](formal/Bipartite.lean) starts with arbitrary finite subsets and the cross-pair covering hypothesis. It checks the nine-block obstruction and the ten-block construction. The theorem concerns a bound of twelve on the **sum** of the two side sizes of each rectangle. Unrestricted biclique covers, bounded degree on one side and minimum-total-cost covers have different objectives. Related literature includes [Alon and Kleitman on geometric rectangles](https://collaborate.princeton.edu/en/publications/covering-a-square-by-small-perimeter-rectangles/) and [Gu on bounded bicliques of complete graphs](https://arxiv.org/abs/1511.02845). Historical priority for the finite auxiliary calculation is undetermined.

## Two doubled four-types meet exactly once

Let T and E be distinct rank-four types each occurring twice. If their intersection has at least three elements, the two copies of E alone use at least four units of T's allowance of two. Suppose instead they meet in two coordinates. The two copies of E spend all of T's allowance, and vice versa. The other 36 points therefore meet T exactly once and E exactly once.

The two shared coordinates can accommodate at most 16 of these points, since the four specified copies already appear in each. The points avoiding the shared coordinates must each use one of the two coordinates of T outside E. These two coordinates have room for at most twenty such points. The two bounds add to 36, so both hold with equality. Each of the sixteen points in the first part lies in just one shared coordinate and uses no other coordinate of T∪E. Each of the twenty points in the second part avoids both shared coordinates. Consequently **all 320 pairs between the two parts must be covered in the nine coordinates outside T∪E**. The preceding theorem rules this out. The only possible intersection size is one.

This conclusion applies to every hypothetical solution, irrespective of symmetry, labeling, the Project 001 witness, or any chosen local search template.

## Eleven doubled types are impossible

In fact no eleven distinct pairwise linearly intersecting four-types can occur, even once each. Call eleven such sets lines and use only their occupied block coordinates. No coordinate has degree above four. If one met five lines, those five would have pairwise disjoint remainders, so any line missing the coordinate would have to use at least five coordinates. All eleven would then go through the same coordinate, requiring 34 coordinates in a ground set of fifteen.

On each line, summing (degree−1) over its four coordinates gives ten, as it meets the ten other lines exactly once. Thus summing (4−degree) on the line gives two. Every occupied coordinate has degree 2, 3 or 4. If u,v,w count coordinates of those degrees, counting the total deficit over all lines and then counting incidences gives

```text
4u + 3v = 22,       2u + 3v + 4w = 44.
```

The nonnegative integer solution is (1,6,6), so exactly thirteen coordinates are occupied. Each degree-four coordinate is collinear with every other occupied coordinate: its four lines contain twelve distinct partners. Three coordinates cannot meet all eleven lines. If at most one has degree four, the degree sum is at most ten. If exactly two have degree four, they share a line, giving at most ten hits after removing duplication. If all three have degree four, their pencils intersect pairwise and their union has size at most ten.

Every one of the forty points must therefore use at least four of the thirteen occupied coordinates. That requires at least 160 incidences in 156 slots. Selecting any eleven members would give the same contradiction for a larger linear family. Since doubled four-types form a linear family, **there are at most ten doubled four-types**. At least ten distinct four-types of all multiplicities are required. Configurations with many distinct singleton four-types remain a major obstacle.

The finite-block reduction to two groups and the eleven-line argument are given here as ordinary mathematical proofs. The accompanying Lean module establishes the auxiliary cross-cover theorem and the general multiplicity inequality.
