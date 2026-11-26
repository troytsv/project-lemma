# Bounded pencil probe with one duplicated exterior word

Fix four physical rays through block zero. Their multiplicities in the three layouts are `(2,1,1,1)`, `(2,2,1,1)`, and `(2,2,2,1)`. Permute the rays to place the doubled rays first. Independently permute the symbols of each ray to turn the doubled exterior word into `0000`. After these two normalizations, enumerate labeled families without any further symmetry quotient. Each family is visited in increasing word index, once for each size requested.

The probe assumes one doubled exterior row and seven or eight distinct exterior words. Each pair of distinct words has one or two agreements by `pencil_word_agreements`. The doubled word consumes three of each copy's five excess incidences, so at most two neighbors agree with it twice. Seven distinct words give eight physical exterior lows and require twelve low centers to reach twenty lows. Eight distinct words give nine exterior lows and require eleven or twelve low centers.

For each surviving word family and each applicable layout, enumerate residual low center rows as a multiset. Each such row has block zero and either two petal positions and one spare or three petal positions. Its petal positions meet every exterior word. The search tracks the rank-four excess budget of five for each selected physical point, counting both copies of every doubled row, as well as the residual excess budget of the anchor on each ray. A center petal position costs one unit to each anchor on that ray. With twelve low centers, every center uses exactly five excess incidences within block zero by `full_low_block`, so the anchor budgets and the selected center budgets must be tight, and every center meets every exterior word exactly once. With eleven low centers the budgets are upper bounds. That branch leaves the high center wholly unspecified.

The check permits repeated residual types and does not try to complete the other exterior points or certify that a surviving partial configuration extends to a cover. It also omits any light-column tests beyond the one used in the pairwise agreement theorem. A layout with exhaustive search and zero survivors fails the stated necessary conditions. A timed-out prefix cannot exclude a layout.

Run `py -B pencil_eight_probe.py --seconds 42` from this directory. The JSON receipt contains CPU time, word and layout counts, completion status, and the first surviving sample in each case. The script caps the requested limit at 44 CPU seconds.

## Corrected exhaustive replay

The replay completed in 2.39 CPU seconds. An earlier timed-out run was invalid. An empty candidate tail could continue branching at size seven, introducing the phantom index `-1`. The corrected loop requires a nonempty tail. A brute-force comparison on a fixed small pool verifies all eight seven-word families and its one eight-word family, including the independently computed word excess budgets. Empty-tail controls confirm that a completed seven-word prefix is emitted once and an incomplete prefix with no candidates is never emitted. The full run verifies strictly increasing, in-range indices.

All 4,672 seven-word families and all 512 eight-word families passed the exterior rank-four budgets. Every applicable center multiset search exhausted its candidates without finding a witness.

| Ray multiplicities | Seven words, 12 low centers rejected | Eight words, 12 low centers rejected | Eight words, 11 low centers rejected |
| --- | ---: | ---: | ---: |
| `(2,1,1,1)` | 4,672 | 512 | 512 |
| `(2,2,1,1)` | 4,672 | 512 | 512 |
| `(2,2,2,1)` | 4,672 | 512 | 512 |
