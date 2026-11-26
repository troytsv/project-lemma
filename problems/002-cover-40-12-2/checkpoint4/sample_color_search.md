# Exact twenty-low-row sample search

This conventional replay searches the 16 marked layouts from the exact-sample reduction. The input fixes five rank-four row masks and their multiplicities. Each additional row represents one distinct low point. The target is exactly `15 - d` additional rows when `d` fixed rows have two copies, so a successful sample contains twenty points. The test does not place the other twenty points of a cover.

The candidate universe consists of all four-subsets of the 15 columns. Every candidate passes `fits` together with the fixed rows. An edge joins two candidates only when `fits` accepts those candidates together with the fixed rows. For each selected prefix, the search removes candidates exceeding a row's remaining repeat allowance, a column's capacity, or a light-column budget. It removes additional edges when the endpoints together overspend a selected row's repeat allowance or would create a second distinct triple partner. All these checks are necessary for a sample extending the prefix. When the search reaches the target, it calls `fits` again on the complete set, including physical copies of the fixed rows.

For each tested subset of selected axes, the sum of their residual repeat allowances bounds the number of new rows paying a positive repeat at any of those axes. The other new rows must come from the clean candidate subset. Greedy coloring partitions that subset into classes with no compatibility edges. A compatible selection uses at most one row per class. If the remaining target needs `k` clean rows and the coloring has `c` classes, a solution must use at least one row from any chosen `c - k + 1` classes. The search branches on the union of the smallest such classes from the best axis subset it tested. Removing each branched row before visiting its child prevents duplicates while still allowing that child to use any later branch row. The search uses no symmetry quotient.

The positive control fixes two actual singleton masks, 24705 and 20609, that `fits` accepts for case 0. The ordinary and required-mask runs both recover that pair. The negative control adds 18561, giving a three-row sample whose pairs each pass `fits` but whose whole subset fails, and the search exhausts it. A separate deadline control forces a timeout before preparation and verifies that the driver reports truncation. Direct enumeration of three- and four-row subsets on seven-candidate projections also agrees with the search in 32 comparisons, of which 20 found a valid extension and 12 exhausted the projection.

Run from this directory with the Windows Python launcher.

```powershell
py -B sample_color_search.py --controls
py -B sample_color_search.py --all --seconds 27
py -B sample_color_search.py --case 0 --required 338 --seconds 10
```

Case numbers are zero-based. A run with `--required` searches only samples containing that extra row. CPU time includes candidate and pair-graph preparation. The per-case ceiling is 60 CPU seconds and the batch also enforces an aggregate ceiling.

## Results

All 16 searches exhausted their branches at the 27 CPU-second per-case setting. Across 214,432 visited nodes, none reached a target-size leaf. The batch used 114.55 CPU seconds across the reported cases, including preparation. These are conventional search results. There is no independently replayed proof certificate for this run.

| Case | Doubled masks | Extra rows needed | Candidates | Nodes | Deepest extra prefix | Preparation CPU s | Total CPU s |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 212, 263, 537, 1121 | 11 | 199 | 10,029 | 7 | 0.47 | 3.33 |
| 1 | 170, 212, 537, 1121 | 11 | 207 | 16,303 | 7 | 0.53 | 6.19 |
| 2 | 269, 534, 1066, 2097 | 11 | 211 | 9,022 | 7 | 0.81 | 4.59 |
| 3 | 195, 534, 1066, 2097 | 11 | 201 | 8,753 | 7 | 0.70 | 4.91 |
| 4 | 263, 537, 1121 | 12 | 205 | 8,244 | 6 | 0.77 | 3.69 |
| 5 | 212, 537, 1121 | 12 | 216 | 14,365 | 6 | 0.73 | 6.27 |
| 6 | 170, 212, 1121 | 12 | 219 | 11,862 | 7 | 0.64 | 5.47 |
| 7 | 534, 1066, 2097 | 12 | 230 | 9,554 | 6 | 0.63 | 4.97 |
| 8 | 195, 1066, 2097 | 12 | 223 | 11,005 | 6 | 0.92 | 7.03 |
| 9 | 195, 534, 1066 | 12 | 224 | 11,206 | 5 | 0.92 | 7.02 |
| 10 | 170, 212 | 13 | 235 | 26,920 | 6 | 1.03 | 16.58 |
| 11 | 170, 263 | 13 | 230 | 16,131 | 6 | 0.98 | 9.30 |
| 12 | 263, 537 | 13 | 224 | 13,897 | 6 | 0.81 | 7.69 |
| 13 | 195, 269 | 13 | 239 | 15,104 | 5 | 1.00 | 9.55 |
| 14 | 269, 534 | 13 | 245 | 12,526 | 5 | 0.83 | 6.69 |
| 15 | 269, 2097 | 13 | 249 | 19,511 | 5 | 0.75 | 11.30 |

The focused control on case 0 with required mask 338 also exhausted at its first node, using 0.47 CPU seconds including preparation.
