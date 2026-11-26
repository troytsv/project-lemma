# Rank restrictions in the twice-intersecting doubled branch

Take two rank-four types, each represented by two points, whose supports intersect in two coordinates. For each of their four points, its identical copy uses three of its five repeated partner incidences and the opposite type uses the other two. The remaining 36 points therefore meet each type exactly once. Write the supports as `{a,b,c,d}` and `{a,b,e,f}`. The 36 points occupy two common groups `A,B` of size eight on `a,b` and four grid cells indexed by `{c,d} × {e,f}`. These group sizes follow from the capacities of eight remaining places on `a,b` and ten remaining places on each grid coordinate. The grid matrix has diagonal entries `t` and off-diagonal entries `10-t`, for `0 ≤ t ≤ 5` after relabeling. Opposite grid cells differ in both coordinates.

In the nine residual blocks, the common points need rank at least three and the grid points need rank at least two. These minima use 88 incidences, leaving twenty residual rank increments. Write `m` for the number of residual-rank-two grid points. The bound of four residual-rank-three points in each common group gives `m ≥ 8`.

## The size-six cells when t = 4

A residual-rank-two point in a size-six cell must meet all sixteen common points and all six points in its opposite cell across two residual blocks. This uses all 22 partner places exactly once. Its two blocks exclude both small cells and all other points in its own cell. Thus the two-block supports of rank-two points in a given size-six cell are disjoint. A cell can supply at most four such points, and if both size-six cells supply them, each supplies at most two because every opposite rank-two point must meet every disjoint support within its two blocks. The total contribution from the size-six cells is at most four, so at least one of the small cells supplies a rank-two point.

If one size-six cell supplies at least two rank-two points, fix their two disjoint pairs of blocks. Every residual-rank-three common point must use one block from each pair. Its remaining block must contain all eight small-cell points, since it must meet all of them and none belong to the two fixed pairs of blocks. The small-cell rank-two point in this remaining block meets its three same-cell partners there. It needs twenty distinct partners outside its anchors, so at most two of its 22 partner places can go to points already covered by its anchors. Three same-cell partners exceed that allowance.

Therefore every common point would have residual rank at least four, spending sixteen of the twenty residual rank increments. At least sixteen grid points would then have residual rank two, whereas the size-six cells supply at most four and the size-four cells at most eight. This proves each size-six cell supplies at most one residual-rank-two point and hence `8 ≤ m ≤ 10` when `t = 4`.

## Upper bound on m when t = 5

For each residual block `j`, let `a_j` count its residual-rank-two grid points and let `b_j` count selected incidences of the other grid points, choosing exactly three of each such point's residual incidences. Thus `sum a_j = 2m`, `sum b_j = 3(20-m)` and `sum b_j^2 ≤ 3(20-m)^2`. A rank-two grid point must meet all sixteen common points in its two blocks, so those two blocks have at most six partner places occupied by other grid points. Summing over the rank-two grid points gives

\[
\sum_j a_j(a_j+b_j-1)\le 6m,
\quad
32m\ge 4\sum_j a_j(a_j+b_j)
\ge \frac{(60+m)^2}{9}-3(20-m)^2.
\]

The last step uses `4a(a+b)=(2a+b)^2-b^2` and Cauchy–Schwarz. The rightmost bound minus `32m` is a concave quadratic in `m`, strictly positive at both endpoints of `[13,20]`, so `m ≤ 12`.

At `m = 12`, both inequalities are tight. Every `2a_j+b_j` equals eight, and every `b_j` is zero or eight. Exactly three rows have `b_j = 8` and `a_j = 0`, while the other six have `b_j = 0` and `a_j = 4`. These selected incidences must include every other grid incidence, since both inequalities are tight and any additional such incidence in a row with `a_j = 4` would overspend the six-partner bound. A grid point also cannot add an incidence on a row with `b_j = 8` because all eight higher-rank grid points already occur there. Hence rank-two grid points and higher-rank grid points never meet in a residual block. A cell containing a rank-two point must therefore have its opposite cell entirely of rank two, and then it too must be entirely of rank two. With `t = 5`, each opposite pair contributes ten points, which cannot sum to twelve. Thus `8 ≤ m ≤ 11` when `t = 5`.

These are necessary conditions in this branch. The arguments here use only counting and integer rank bounds.
