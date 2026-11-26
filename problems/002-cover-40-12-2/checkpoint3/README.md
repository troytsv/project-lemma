# Problem 002 · Four doubled patterns at most

**25 November 2026.** In a fifteen-block covering of forty points by twelve-element blocks, **at most four rank-four membership patterns can occur twice**. There are **20 to 26 rank-four points**. If there are 26, exactly four patterns are doubled. The exact covering number remains 15 or 16. The [dated novelty review](NOVELTY.md) identifies the published results used here and the refinements whose priority remains uncertain.

## Why checking twenty and twenty-one suffices

Fix the entire set of doubled rank-four types in a putative covering and put down its two copies of each. All further rank-four points have distinct membership masks. Each meets every fixed point. Across its 39 partners a rank-four point has only five excess units, counting an intersection of size j as j−1 units. Each copy of a doubled type has only two units left after its partner.

Suppose there are at least 21 rank-four points. Select any 21 including both copies of every doubled type. Discarding other low points weakens all local upper bounds on excess and on block loads. The matching and light-block restrictions of the [previous checkpoint](../checkpoint2/low-count/POPULATION.md) likewise apply to this selection: two distinct types meeting in three coordinates differ on two blocks, both with at most four low points, or at most two if one type is doubled. No low point belongs to both differing blocks. For the five- and six-type classes, the independent search excludes every such selection of 21. The two classes previously settled by parity and an exact certificate can be taken directly from the previous checkpoint.

If there are exactly twenty rank-four points, all other twenty have rank five: their total rank is 180−80=100. For each surviving selection of twenty, enumerate the 3,003 rank-five masks. A mask must hit every fixed point, consume only available excess, and avoid full blocks. Each block must be filled to twelve. The excess at every low type must be filled exactly as well. For example, if a low type needs positive residual excess but every possible rank-five mask hits it only once, completion is impossible. A coordinate needed by some but fewer than twenty high points must occur in some admissible masks and be absent in others. Individual impossibility of these requirements sufficed.

| Doubled count | Catalogue rows | Result |
|---:|---|---|
| 6 | 1–3 | At 21, every selection fails. At 20 the search reaching the high-point test kept 4, 18 and 12 low supports respectively. All failed a coordinate or excess test. |
| 6 | 4 | Excluded by the independently replayed graded certificate in checkpoint 2. |
| 5 | 1, 3, 4 | At 20 and 21 every selection fails the low-point conditions. |
| 5 | 2 | Five distinct types with binary sum zero violate the previous parity inequality. |
| 7 or more | All | Already excluded in checkpoint 2. |

**Independent replay.** The first search branches on individual types in reverse greedy-color order, updating capacities as each is chosen. A second program independently generates all four-types, forms a looser intersection graph, partitions it into independent classes, and branches on skipping a class or choosing each of its members. Both branches are exhaustive: at most one vertex of an independent class can lie in a pairwise-intersecting completion. The second implementation checks the matching and light-block restrictions at leaves. Its larger leaf counts are expected. It recomputes rank-five feasibility directly from all physical low points. Integer bitsets and counts are exact, and neither checker needs a solver. [Independent enumeration](verify_population.py) · [Independent extension tests](verify_five_six.py) · [First search receipts](high.json) · [Completed five-pattern rerun](high-five3.json)

At the previous checkpoint n=27 required five or six doubled types; both options are now excluded. At n=26 only d=4 remains. The three four-type configurations are a common pencil, three concurrent lines and a transversal, or six distinct pair intersections. The first search additionally excluded the common pencil at n=26. The other two runs hit their time cap. The stronger two-program verification above concerns all five- and six-type classes. [Four-type experiment](four-26.json)

## Zero-duplication control and construction

The [low-excess lemma](LOW-EXCESS.md) applies to any twenty distinct rank-four types. At least one point must spend four of its five excess units within that selection. This excludes the previous scalar test example and gives a pivot restriction even when no type is doubled. The proof specializes published excess-matrix methods and uses the integer column sums in the equality case. A [finite rank check](check_excess.py) independently computes the boundary examples. The [code comparison](check_subcodes.py) relates the previously enumerated ten-pattern cases to classical geometry.

The constructive search found low supports in three six-pattern classes before testing their higher-rank completions. No complete cover survived. The known sixteen-block upper witness and the unrestricted fifteen-block lower bound still apply. The next useful investigation is the four-pattern case with a fixed high-excess pivot when there are twenty distinct low types, alongside the two remaining four-pattern geometries at population 26. A covering with fewer distinct types need not have that pivot, so keep those cases separately.

## Reproduction and effort

Run the following commands in this directory with Python 3.10 or later, without optimization. The first command checks the earlier catalogue, parity and six-pattern row 4 certificate. The second verifies the full new five- and six-pattern exclusion; it completed in approximately 46 process CPU seconds on the project machine. The last two are small arithmetic and coding-theory controls.

```text
python -B ../checkpoint2/replay.py
python -B verify_five_six.py
python -B check_excess.py
python -B check_subcodes.py
```

For discovery replay, run `python -B high_search.py`. Its default timing cap can leave a class incomplete on a different machine. The independent proof replay has no time limit and uses no saved search outcome as an oracle. The saved search JSON files preserve failed, partial and successful attempts. The supplementary population scans and independent replays together consumed approximately three to four local CPU-minutes in this follow-up; the individual timings in the receipts are more precise than this aggregate estimate.
