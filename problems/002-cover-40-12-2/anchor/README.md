# Four-block anchor reduction for C(40,12,2)

Any 15-block cover has 180 point incidences. Each point has rank at least four because three 12-blocks can cover at most 33 of its 39 partners. The total excess above rank four is exactly 20, so there are at least 20 rank-four points. Fix any one of them as the pivot `x`. Its four blocks are the anchors, and the other eleven blocks are residual blocks.

## Complete enumeration of anchor layouts

Give every point other than `x` its nonempty signature in the anchor blocks. The 39 signatures account for 44 incidences, so the shared signatures, those of size at least two, obey

\[
\sum_{S:\lvert S\rvert\ge2}(\lvert S\rvert-1)n_S=5.
\]

The shared signatures determine the singleton group sizes by `g_i = 11 - sum(n_S for S containing i)`. Each group has at least six points. Conversely any multiset of shared signatures of weight five fills out to four 12-blocks covering every pair through `x`. Relabeling the anchor blocks gives the only remaining equivalence for these partial incidence layouts, since nonpivot points with the same signature can be freely permuted.

There are 561 labeled shared multisets and 41 orbits under anchor permutations, distributed as 1, 8, 14 and 18 orbits with two, three, four and five shared points, respectively. The verifier independently generates the labeled multisets by a weighted recursion and by combinations with replacement. It checks the orbit total with Burnside's lemma. Signature masks in the JSON use the least significant bit for the first anchor.

## Rank-four bounds within each singleton group

For each rank-four point, its four blocks have 44 partner incidences and cover 39 different partners. Exactly five incidences repeat an already covered pair (multiplicity minus one, summed over partners).

Fix one singleton group of size `g`. Write `m` for the number of its rank-four points. In a residual block `j`, let `a_j` count those points and let `b_j` count the other points of this anchor, excluding `x`. Each counted rank-four point shares its anchor with the other `a_j + b_j - 1` points. Each such residual co-occurrence spends one repetition from that rank-four point's budget. Therefore

\[
\sum_{j=1}^{11} a_j(a_j+b_j-1)\le 5m,
\qquad \sum_j a_j=3m.
\]

Each of the `g-m` higher-rank singleton points contributes at least four residual incidences to the `b_j` counts. Each shared point `y` in the anchor contributes at least `4 - |S_y|`. The joint sum of these terms gives a lower bound for `sum b_j`. Each `b_j` is at most `11-m`. To minimize the left side for any sorted `a_j` sequence, put the required `b_j` incidences on the smallest `a_j` entries first, up to this per-block capacity. The verifier minimizes over all integer partitions of `3m` into eleven bounded entries, allowing zeros. This relaxation does not require the residual blocks to cover any previously uncovered pairs.

| Singleton group size | Upper bound on its rank-four count |
| --- | --- |
| 6–8 | Group size |
| 9 | 6, 7, 8 or 9, depending on the shared signatures |
| 10 or 11 | 6 |

## Two rank-four points with triple signatures

If rank-four point `y` belongs to exactly three anchors, it occurs in exactly one residual block. That residual block must contain the entire singleton group `G` of the missing anchor. A member of `G` must meet 28 partners outside its own anchor. The forced block can supply at most `12 - |G|` such partners. With `|G| ≥ 7`, even two additional residual blocks cannot supply the rest, so every member of `G` has rank at least five. With `|G| ≥ 10`, if two distinct residual blocks both contain `G`, their combined contribution is at most four, and a point of rank five can cover at most 22 more. In this case every member of `G` has rank at least six.

Exactly five orbits have two shared points of signature size three. Both points cannot have rank four in four of the five orbits. In the fifth orbit, if both have rank four, their single residual block must be the same block and must contain exactly the two points and the ten points in their common missing singleton group.

- **Same missing anchor.** The missing group has size 10 or 11. Distinct residual blocks force twice the group size in rank excess. For size 10 another singleton group of size nine has a rank-four cap of eight and therefore supplies at least one more excess. Thus the residual blocks must coincide. A coincident block has room for size 10 only.
- **Different missing anchors.** The two forced rows are distinct because each contains its designated singleton group of size 9 or 10, and the groups are disjoint. Their missing groups use at least 18, 19, or 20 total excess, depending on the orbit. The singleton caps for the other two groups bring the lower bound to exactly 20 in each orbit. Equality fixes each non-rank-four point at rank five, forces each group to attain its associated cap (zero rank-four points in the two missing groups), and leaves the sole shared double point at rank four. The two forced rows cannot contain the opposite triple point because that point also has just one residual row.

For the different-missing case, the verifier fills the zero to two available slots in each forced row with any multiplicities of five types: rank-four and rank-five singleton points of each common anchor, and the shared double point. Fewer occupied slots are allowed to account for other possible points. It subtracts the selected memberships from those required in the remaining nine rows. Each forced row contains its own triple point, whose signature contains both common anchors, so it contributes one to `b_j` in both repetition inequalities. The same partition and minimum-cost calculation on the nine ordinary rows checks both inequalities. This relaxation has no feasible slot assignments in any of the three different-missing orbits. All 41 original anchor layouts remain possible at the level of unmarked signatures alone.

## Reproduction

Run `python check_anchor.py` with Python 3.10 or newer. The emitted JSON includes all canonical layouts, their per-group rank-four count options, the rule for each two-triple layout, and process CPU time. The checked-in run used 0.15625 Python process CPU seconds. The finite checks cover anchor classification and the stated rank restrictions. They do not determine whether a 15-block cover exists.
