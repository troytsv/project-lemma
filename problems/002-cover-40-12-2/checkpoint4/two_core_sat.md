# Geometry A SAT pilot

The four doubled types are 212, 263, 537, and 1121. Type 170 occurs once. An exact-four cover has at least 20 rank-four points, so these nine fixed points require at least 11 additional distinct singleton types. Of the 1,365 four-subsets of 15 columns, 217 are distinct from the fixed types, meet all five fixed types, and fit their own repeat budget against the fixed rows.

The SAT model selects a subset of those candidates. It enforces pair coverage, every selected row's weighted repeat bound of five, and the 12-point bound for every column. Fixed doubled rows have already spent three repeats on their other copy. All repeat and column capacities on the selected subpopulation are upper bounds. Prefix counters encode weighted sums by repeating a literal the appropriate number of times. The optional strong model imposes triple-partner uniqueness and the two light-column consequences. The differing columns of a triple pair cannot share a selected low row, and their low loads are at most four, or at most two if an endpoint is doubled.

| Model | Clauses | CaDiCaL 2.1.2 result | Solver wall time |
| --- | ---: | --- | ---: |
| Pair coverage, repeat and column capacities | 186,738 | SAT | 11.329 s |
| Plus triple matching and light columns | 214,268 | Timeout | 15.010 s |
| Strong model with candidate 106 required | 214,269 | UNSAT | 0.110 s |

The independent witness evaluation checks the 11 singleton masks in the base receipt directly against all base constraints. The witness has two triple partners, 8740 and 16932, for 2596, so it violates triple matching. It also violates the light constraint for the fixed 170 and selected 106. These overlap in three positions. Column mask 64 is one of their two differing positions and already holds four fixed copies from 212 and 1121. Selecting 106 alone puts at least five points in that column, exceeding the light cap of four. This direct count explains the restricted UNSAT result without needing its certificate.

The same fixed-row light test rules out 18 of the 217 candidates before search. The counts against the fixed rows in order are 6, 1, 1, 1, and 9, with disjoint sets of rejected candidates. The unrestricted strong CNF yielded no result within the limit.

The restricted run produced a 1,143,775-byte text LRAT with 38,768 lines, including 14,906 deletions. The receipt records its SHA-256. The probe can retain the DIMACS and LRAT by passing a basename through `--retain`. No independent LRAT checker was run.

From the workspace root, use the local Python launcher and Lean-distributed CaDiCaL as follows.

```powershell
$script = 'project-lemma/problems/002-cover-40-12-2/checkpoint4/two_core_sat.py'
$solver = '.tools/lean-4.36.0-windows/bin/cadical.exe'
py -B $script --solver $solver
py -B $script --solver $solver --light
py -B $script --solver $solver --light --require 106 --seconds 3
```
