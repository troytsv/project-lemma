# Rank-four population bounds from the centered Gram matrix

Let n be the number of rank-four points in a hypothetical cover whose fifteen blocks all have size twelve, and d the number of doubled rank-four types. The earlier arguments give n ≥ 20 and d ≤ 10. The inequalities below force n ≤ 31. If d = 0, they force n ≤ 24.

Index the rank-four points individually, including both copies when a type is doubled. For distinct points x,y of rank four, write e_xy = |T_x ∩ T_y| − 1. Set E = Σ e_xy and Q = Σ e_xy², with both sums over ordered distinct pairs of rank-four points. The sum of the excesses for a fixed rank-four point over all 39 partners is at most five, because its four blocks supply at most 44 partner incidences.

Subtract 4/15 from each entry of the n × 15 rank-four incidence matrix. Each resulting row is orthogonal to the all-ones vector, so its Gram matrix G has rank at most 14. The diagonal entries are 44/15 and off-diagonal entries are e_xy − 1/15. Cauchy–Schwarz on the eigenvalues gives

    (44n/15)² / 14 ≤ tr(G²)
                   = 43n/5 + n²/225 + Q − 2E/15.

In particular, Q − 2E/15 ≥ 961n²/1575 − 43n/5. For each row, maximize the sum of e² − 2e/15 over the possible positive integer excess entries with total at most five.

- A doubled point has one entry 3, from its identical copy. The maximum is attained by entries 3 and 2, with value 13 − 10/15.
- A singleton point with at most one overlap of size three with another rank-four point has at most one entry 2, and all other entries are at most 1. The maximum is attained by entries 2, 1, 1, 1, with value 7 − 10/15.
- A singleton with two overlaps of size three can have entries 2, 2, 1, giving at most 9 − 10/15.

The [four-block anchor result](../../anchor/README.md#two-rank-four-points-with-triple-signatures) says that if a rank-four point has two rank-four partners with overlap of size three, they share the same three anchor blocks and the same residual block. Thus the two partners are a doubled type. The doubled type can be associated to at most one singleton of this kind, because each copy has only two units of excess available after accounting for its identical partner. Three overlap-three partners would exceed any single point's budget of five.

Consequently there are 2d doubled rows and at most d exceptional singleton rows. Summing the row bounds gives Q − 2E/15 ≤ 19n/3 + 14d. Combining the bounds yields

    22050d ≥ 961n² − 23520n.

| n | 20–24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower bound on d | 0 | 1 | 2 | 3 | 5 | 6 | 8 | 9 | 11 |

The right-hand side increases for n ≥ 20. The earlier bound d ≤ 10 rules out n ≥ 32. The [second checkpoint](../README.md) rules out d ≥ 7, hence **n ≤ 29**. Without the two-triple-signature result, use 9 − 10/15 for every singleton row to obtain the weaker inequality 12600d ≥ 961n² − 26670n, which still yields n ≤ 31 and gives n ≤ 27 when d = 0.

## Degree moments and the gap at low n

Let a_i count the rank-four points in block i. With all blocks of size twelve, Σ a_i = 4n. The ordered excess within the rank-four population is E = Σ a_i² − n² − 3n. The excess over rank-four to higher-rank pairs, counted once per pair, is n² + 8n − Σ a_i². These sum to 5n. Setting b_i = 12 − a_i, the ordered excess among the higher-rank points is Σ b_i² − (180 − 4n) − (40 − n)(39 − n).

For n = 20 and d = 0, these scalar checks, even alongside the Gram trace bound, admit the degree vector (2, 2, 2, 2, 2, 5, 6, 6, 7, 7, 7, 8, 8, 8, 8), with Σ a_i² = 520. The three excess totals are E = 60, low to high 40, and high to high 280. At the level of abstract excess entries, put two edge-disjoint perfect matchings on the twenty low points, one of weight 2 and one of weight 1. The resulting E = 60 and Q = 100 satisfy the spectral scalar inequality, with one overlap-three partner per row and two remaining excess units for higher-rank partners. Each high point has rank five in this scalar test. Assign unit low-to-high excess along two disjoint perfect matchings between the two populations, and unit high-to-high excess along a 14-regular graph on the twenty high points. For example, on cyclic indices modulo twenty, join high indices of difference ±1 through ±7. This supplies fourteen high-to-high units per higher-rank point and two low-to-high units per point in each population. The example establishes compatibility of these scalar tests only; realization by fifteen block columns and the rank constraint on an actual Gram matrix are still required. This calculation gives no positive unconditional lower bound on d.
