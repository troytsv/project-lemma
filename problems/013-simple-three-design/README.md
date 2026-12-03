# Halving and Intersection Restrictions for Triple Designs on Sixteen Points

**Problem 013.** Can eighty distinct seven-point blocks cover each triple on sixteen points exactly five times? The unrestricted question remains open. Version 5 fixes 35 blocks through one point at full weight. After that point is removed, twelve triples occur in three of the remaining six-point blocks. Assigning weights between zero and one to blocks away from the fixed point satisfies every triple equation exactly. This leaves the question of choosing actual blocks, each with weight one. [Paper and source archive](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v5.0.0) · [Exact rational witness](checks/unbalanced/positive-13.json)

## Completing the triple counts with fractions

The 35 prescribed blocks use 16 points, with point 15 in every block. On removing point 15, every pair of the other points is covered five times. Of the 455 triples on those points, 222 occur once, 221 twice and twelve three times. In particular, the triple `{0,2,8}` occurs three times. The witness supplies 443 positive weights for seven-point blocks avoiding point 15, with common denominator `519813860918`. Those weights add to 45. Together with the 35 full blocks, they give total weight five at each of the 560 triples. An integral completion would instead have to select 45 distinct seven-point blocks away from point 15. [Reader’s guide](GUIDE.md#what-changes-if-we-allow-fractions) · [Prior work](PRIORITY.md#bounded-fractional-completion-in-version-5)

## What happens around a single point

Fix one point and keep the 35 blocks containing it. Remove that point from each block. Every pair of the other fifteen points then occurs together exactly five times. If each triple occurs once or twice, the 35 blocks have just one possible disjointness graph. They split into seven rings of five. Each block is disjoint from its two neighbours in its ring and meets all other blocks. This is a theorem about actual point sets and assumes no symmetry.

The rings give a code previously classified by Sven Polak. Ziba Eslami had already excluded its block family as the neighbourhood of a point in the sought design. Consequently, at every point of a hypothetical design, some quartet through that point occurs zero times or at least three times. [Pentagon proof](formal/Pentagons.lean) · [Code reconstruction](formal/LeeEncoding.lean) · [Prior work](PRIORITY.md)

## Halving and overlapping blocks

Every index-ten design invariant under the specified affine group of order 80 belongs to one isomorphism class. None of these larger designs contains an index-five subdesign, even when the selection is completely asymmetric. In any possible index-five design, three blocks through five common points have disjoint remaining pairs. A block can share six points with at most one other block. At a quartet appearing in four blocks, at most three outside points can occur in exactly two of them. [Halving result, version 1](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v1.0.0) · [Overlap results, version 2](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v2.0.0)

## Useful bisections

A useful bisection splits the points into two sets of eight. Every block meets both sides, and each side meets at most one block in exactly one point. Any hypothetical design has at least **735 useful unordered bisections** and at least **200 unordered pairs** of useful bisections that differ by exchanging one point from each side. The Lean theorems are `Design16.GoodCuts.many` and `Design16.GoodCuts.adjacent_density`. The latter counts the two orders of each pair and gives the bound 400 in that convention. [Abundance proof](formal/GoodCuts.lean) · [Adjacency count](formal/GoodCutDensity.lean)

The adjacent-cut obstruction concerns one `00/00` profile. Orient the two cuts so their chosen sides share a seven-point set and differ by points `p` and `q`. Both cuts would have histogram `0, 0, 16, 24, 24, 16, 0, 0`. The table gives counts by intersection size with the common seven-point set, in order from zero to seven.

| Roots in the block | Counts |
| --- | --- |
| Neither | 0, 0, 9, 3, 3, 9, 0, 0 |
| `p` only | 0, 0, 0, 21, 0, 0, 0, 0 |
| `q` only | 0, 0, 0, 21, 0, 0, 0, 0 |
| Both | 0, 7, 0, 0, 7, 0, 0, 0 |

An analytic count of core-pair incidences rules out that profile. The Lean theorem is `Design16.AdjacentObstruction.physical_profile_impossible`. [Profile proof](formal/AdjacentObstruction.lean) · [Exact theorem contracts](formal/theorem-contracts.json)

## Paper and verification

The [manuscript](paper/paper.pdf) gives the proofs. The [plain-language guide](GUIDE.md) explains the weighted completion, parity argument and block restrictions. The [formal verification instructions](formal/VERIFICATION.md) give the Lean replay and altered-input controls. The [version 4 release](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v4.0.0) records the original pentagon and Lee-code results. [Publication record](PUBLICATION.md)

Run `python3 -B checks/verify.py` and `python3 -B checks/affine.py` for the independent incidence and isomorphism checks. Run `python3 -B checks/intersections.py` for the quartet identity on the historical index-ten design, and `python3 -B checks/useful_cuts.py` for the bisection count and its check on a known index-ten design. Run `python3 -B checks/balanced/verify.py` for independent checks of the path enumeration, the seven-block contradiction and the feasible six-block control. All five entry points use the Python standard library.
