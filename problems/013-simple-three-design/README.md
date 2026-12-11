# Halving and Intersection Restrictions for Triple Designs on Sixteen Points

**Problem 013.** Can eighty distinct seven-point blocks cover each triple on sixteen points exactly five times? In any solution, each group of five points belongs to at most two blocks. Two different blocks can share at most five points. Existence remains open. [Paper and source archive](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v7.0.0) · [Lean proof](formal/PentadCap.lean)

## Why three blocks cannot share five points

Suppose three blocks contain the same five points. Their six other points form three disjoint pairs. Counting the blocks through individual points and pairs then fixes how often each exterior point is missing from the seven blocks that avoid all five. Two ways to count the same sum of squares put it at most 102 and at least 104 in one crucial case. The remaining incidence counts leave just five candidate patterns, each impossible. A search for a design can therefore discard any partial family as soon as a third block contains an already twice-used five-set. [Worked explanation](GUIDE.md#why-five-points-cannot-be-used-three-times) · [Independent layout check](checks/pentad.py)

## Why one exchange is impossible

Two seven-point blocks would share six points if one could be made from the other by exchanging one point. Suppose they share six, and group the other blocks by how many of those six points they use. Counting the blocks through the two exchanged points leaves four possible rows of counts. Counts through the other eight points rule out all four rows. The proof uses the original triple counts and works for any symmetry group. [Reader’s guide](GUIDE.md#why-one-exchange-is-impossible) · [Independent four-row check](checks/six_profiles.py) · [Prior work](PRIORITY.md#the-universal-overlap-bound-in-version-6)

## Completing the triple counts with fractions

Version 5 fixes 35 blocks through point 15. On removing that point, every pair of the other points is covered five times. Of the 455 triples on those points, 222 occur once, 221 twice and twelve three times. In particular, the triple `{0,2,8}` occurs three times. The witness supplies 443 positive weights for seven-point blocks avoiding point 15, with common denominator `519813860918`. Those weights add to 45. Together with the 35 full blocks, they give total weight five at each of the 560 triples. An integral completion would instead have to select 45 distinct seven-point blocks away from point 15. [Version 5 release](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v5.0.0) · [Exact rational witness](checks/unbalanced/positive-13.json) · [Prior work](PRIORITY.md#bounded-fractional-completion-in-version-5)

## What happens around a single point

Fix one point and keep the 35 blocks containing it. Remove that point from each block. Every pair of the other fifteen points then occurs together exactly five times. If each triple occurs once or twice, the 35 blocks have just one possible disjointness graph. They split into seven rings of five. Each block is disjoint from its two neighbours in its ring and meets all other blocks. This is a theorem about actual point sets and assumes no symmetry.

The rings give a code previously classified by Sven Polak. Ziba Eslami had already excluded its block family as the neighbourhood of a point in the sought design. Consequently, at every point of a hypothetical design, some quartet through that point occurs zero times or at least three times. [Pentagon proof](formal/Pentagons.lean) · [Code reconstruction](formal/LeeEncoding.lean) · [Prior work](PRIORITY.md)

## Halving and overlapping blocks

Every index-ten design invariant under the specified affine group of order 80 belongs to one isomorphism class. None of these larger designs contains an index-five subdesign, even when the selection is completely asymmetric. Version 2 showed that three blocks through five common points would have disjoint remaining pairs. The new theorem rules out that configuration. At a quartet appearing in four blocks, at most three outside points can occur in exactly two of them. Version 2 also bounded six-point overlaps to one partner per block. Version 6 rules those overlaps out altogether. [Halving result, version 1](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v1.0.0) · [Overlap results, version 2](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v2.0.0)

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

Run `python3 -B checks/six_profiles.py` to enumerate the four possible endpoint rows independently. The [verification instructions](formal/VERIFICATION.md) list the inherited checks for the affine hosts, bisections, balanced derived designs and fractional witness. All checkers use the Python standard library.
