# Projected rank-five certificates

The certificates rule out a full 15-block cover with twenty rank-four points, twenty rank-five points, and ordered low bonus Q ≤ 52. They cover all 192 nonincreasing partitions of the twenty rank-five points into fibers of sizes 1 through 5. A fiber groups points with the same block membership row. The bound assumes every block has size 12.

Run `py verify.py` from this directory to check the checked-in witnesses with exact Python rationals. Run `py generate.py` to regenerate them. The generator uses floating-point search and checks the selected weights with exact arithmetic before saving them. The verifier independently enumerates the partitions by size frequencies and recomputes the margins using the original squared entries.

## Incidence budgets

Let e(x,y) be the number of shared blocks minus one for distinct points. Every e is nonnegative because the blocks cover all pairs. Summing e over the other 39 points gives 5 for a rank-four row and 16 for a rank-five row. Define Q as the sum of e(x,y)(e(x,y)−1) over ordered distinct rank-four pairs.

For each rank-five fiber i, let mᵢ be its size and choose one representative. A point spends four units on each of its mᵢ−1 twins, so mᵢ ≤ 5 and the remaining budget is bᵢ = 20−4mᵢ. For two distinct representative rows, the excess eᵢⱼ satisfies

```text
0 ≤ eᵢⱼ ≤ min(3, floor(bᵢ/mⱼ), floor(bⱼ/mᵢ)).
cᵢ = bᵢ − Σⱼ≠ᵢ mⱼ eᵢⱼ ≥ 0.
```

Here cᵢ is the excess of the representative against the twenty low points. A low point pays the same excess against all mᵢ copies, so that excess is at most rᵢ = min(3, floor(5/mᵢ)). Set C = Σᵢ mᵢ cᵢ. The ordered low-low excess is 100−C because each low point has five units in total.

## Projection and trace bound

Center each incidence vector in the subspace of ℝ¹⁵ with coordinate sum zero. Let k be the number of size-five fibers and project away the span of their centered representatives. Each of those representatives has squared norm 10/3, and distinct ones have inner product −2/3 because their twins exhaust their budget. Their Gram matrix is 4I−(2/3)J. It is positive definite since k ≤ 4, so the projected vectors lie in a space of dimension at most 14−k.

Every other row meets each saturated representative exactly once. The centered inner product with each saturated representative is −1/3 for a low row and −2/3 for a high row. Since the inverse Gram matrix takes the all-ones vector to itself divided by 4−2k/3, the projection subtracts δ = k/(36−6k), 2δ, and 4δ from low-low, mixed, and high-high entries respectively. The projected squared norms L and H and the three off-diagonal shifts are

```text
L = 44/15 − δ           H = 10/3 − 4δ
a = 1/15 + δ            b = 1/3 + 2δ             h = 2/3 + 4δ
```

Keep every low row with weight one and one projected representative from each unsaturated fiber with nonnegative weight Wᵢ. Scale each vector by the square root of its weight. The Gram matrix has trace T = 20L + H Σᵢ Wᵢ. If E bounds the sum of squares of all its entries, Cauchy–Schwarz on the nonzero eigenvalues gives T² ≤ (14−k)E.

## Energy bound and row recurrence

The low-low energy is 20L² + 380a² + (1−2a)(100−C) + Q by expanding (e−a)². The mixed energy is at most Σᵢ 2Wᵢ[20b² + (rᵢ−2b)cᵢ] by e² ≤ rᵢe. The high-high energy includes the diagonal Σᵢ H²Wᵢ² and the sum of WᵢWⱼ(eᵢⱼ−h)² over ordered pairs i ≠ j.

The verifier uses Q ≤ 52 and combines the terms involving cᵢ into the slack coefficient

```text
2Wᵢ(rᵢ−2b) − mᵢ(1−2a).
```

For row i, the recurrence starts at remaining capacity bᵢ with score zero. For each other unsaturated fiber j, it tries all allowed eᵢⱼ, spends mⱼeᵢⱼ capacity, and adds WᵢWⱼ(eᵢⱼ−h)². It keeps the best score for each remaining capacity. At the end it adds the slack coefficient times the remaining capacity, then maximizes. Summing the row maxima gives an upper bound because it permits each row to choose its excesses independently. The generator uses the equivalent recurrence on spent capacity with the squared entries expanded around eᵢⱼ = 0.

The partition with sizes 5, 4, and eleven 1s uses a signed transfer. A size-one row adds −eᵢⱼ/10 against a size-four row, and the size-four row adds +eⱼᵢ/10 against that size-one row. The transfers cancel for every actual symmetric excess matrix, so the row maxima still bound E.

The witness field t is zero throughout. With exactly one doubled low type, an optional tightening follows from Q ≤ (100−C)+6. Only the two ordered pairs of the doubled low type have excess 3, and each contributes three more to Q than to the excess sum. Choosing t in [0,1] would allow adding t(106−Q−C) before maximizing. In that expression Q+t(106−Q) increases with Q, so Q ≤ 52 still applies. The saved certificates use t = 0 and therefore require neither the one-double hypothesis nor the optional tightening.

## Verified results

For each partition, `witnesses.json` gives the five weights indexed by fiber size, t, the signed transfer coefficient, and the rational margin T²/(14−k)−E. The minimum margin was 1707/812500 across all 192 partitions. A local Windows run used about 1.1 CPU seconds to generate the witnesses and 1.0 CPU seconds to verify them. Removing one witness made verification exit with status 1 and report coverage of 191 of 192 partitions.

Python supplies an independent arithmetic replay. The [Lean checker](../ProfileChecker.lean) checks a conservative integer rounding of the same row bound, and [ProfileExclusion](../ProfileExclusion.lean) connects all 192 cases to the physical forty-point covering. The rounded comparisons and the independent Python margins are distinct verification results.
