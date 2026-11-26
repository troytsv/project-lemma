# Marked four-double pencil exclusion

Fix exactly four doubled rank-four types `15, 113, 897, 7169` and the rank-four singleton `1170`. There are at least twenty rank-four points. Thus the eight doubled points must extend to twelve distinct rank-four singleton types including the mark. The search checks a relaxation of this extension problem. It uses pair intersections, their excess budgets, the center capacity, and the previously proved light-coordinate inequality in `../formal/LightPrefix.lean`.

## Ternary reduction

The four types have a common center, four disjoint petals of three coordinates each, and two unused coordinates. Every singleton type meets all four types. A singleton off the center has exactly one coordinate in each petal. It is a length-four ternary word. The mark is one of these words. At most four singletons can use the center, which is already used by the eight doubled points.

A singleton on the center can use one or two petal coordinates. It has three positions to fill besides the center and there are only two unused coordinates. Each petal coordinate spends two of its five excess incidences because the petal belongs to a doubled type. If a center singleton used just one petal coordinate, every word would have to use it in order to meet the singleton. There are at least eight words. Restrict to any eight of them. On each of the three remaining coordinates, the lowest possible unordered repetition count is `binom(2,2) + 2*binom(3,2) = 7`, by balancing their three symbol counts. Each such coincidence spends one repeat for each of its two words, since the common coordinate already covers the pair. The eight words would spend at least `2*3*7 = 42` repeats against a combined budget of 40. Hence every center singleton uses two petal coordinates and one unused coordinate, and has exactly one excess incidence available after accounting for the doubled points.

## Branching and checks

The checker selects center rows first, then the words meeting the mark in two or three coordinates, then the words meeting it in exactly one. The middle stage is small because each of its choices spends part of the mark's five-repeat budget. Each doubled type has allowance two after accounting for the other copy. Each other rank-four word has allowance five, from `44 − 39`. Every selected type must meet every other selected type. Each additional meeting beyond the first consumes its multiplicity-weighted share of these allowances.

The first two stages use coordinate permutations preserving the mark and the unordered set of doubled types. At a prefix, the group fixes all chosen singleton rows individually. For the orbit of a representative `x`, the exclusion branch can drop the whole orbit. The inclusion branch must keep all still-available orbit members other than `x`, then shrink to the subgroup fixing `x`. The exclusion is complete because a solution using any member of the orbit can be moved to use `x`; the solution may use more than one orbit member. The final stage uses no symmetry. It uses greedy independent classes in a compatibility graph to bound the number of words that can be selected. A solution takes at most one word per class, so once branching has exhausted the last classes there is no need to branch in a prefix of fewer classes than the remaining target.

For distinct selected masks whose common triple is `S` and whose differing coordinates are `a,b`, the physical light-coordinate check requires no selected point to use both `a,b`, and the load on each coordinate plus twice the number of selected points containing `S` is at most eight. This is checked with copies of the doubled masks included, using `physical_light_prefix`. All three checks are monotone under extending the selection, so a violating prefix can be discarded.

## Replays

Use Python 3.10 or newer from this directory.

| Invocation | Outcome | Center nodes | Costly-word nodes | Simple-word nodes |
| --- | --- | ---: | ---: | ---: |
| `python -B pencil_probe.py --split-mark` | Excluded | 74 | 682 | 379 |
| `python -B pencil_probe.py --split-mark --no-symmetry` | Excluded | 9,147 | 140,466 | 45,785 |
| `python -B pencil_probe.py --split-mark --relaxed` | Known low-point packing found | See receipt | See receipt | See receipt |

The identity-only replay checks the result without relying on the symmetry reduction. The third run disables the physical light-coordinate test. It must recover the known 20-point positive control and verify that the physical test rejects it. In particular, the control uses four center masks in the same initial orbit. An earlier faulty implementation removed the entire orbit on the inclusion branch as well and incorrectly excluded the relaxed case. The regression would fail for that implementation. The JSON receipts include CPU time and the exact inputs. The scope is the specified marked four-double pencil. This checker is a standalone conventional replay and does not supply a Lean theorem.
