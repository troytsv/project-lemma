# What the extension certificates prove

Represent a physical point by its nonzero 15-bit membership mask. Pair coverage means every two masks intersect. Each coordinate has capacity twelve. A packing with smaller blocks can always be padded before studying the distribution of rank-four types. The classification concerns the usual exact-size blocks.

Fix d distinct doubled rank-four masks; distinct ones intersect exactly once. Two physical copies of each are now fixed. A coordinate used by j fixed types has residual capacity 12−2j. For each fixed type T, the residual masks R have **exactly two units of intersection excess**:

    Σ_R (|R ∩ T|−1) = 2.

Indeed, the 48 incidences across T include eight from the two copies, and the other 38 points use 40, for surplus two. Other doubled types use none of that surplus. Summing the d equalities shows at least max(0,40−4d) residual points must meet every fixed type exactly once. The proof relaxations may use ≤ in place of equality.

## Integer price certificates

Each residual mask has a column of nonnegative resource usages, starting with the 15 coordinate indicators and the d intersection excesses. Give the resources nonnegative integer prices p and choose a positive integer unit D. If all columns cost at least D and the total priced capacity is below D times the number of points still needed, the fixed types cannot extend. The two ten-type classes have these direct contradictions:

| Catalogue row | Required points | Minimum unit price | Total available | Total required |
|---:|---:|---:|---:|---:|
| 1 | 20 | 6 | 100 | 120 |
| 2 | 20 | 2 | 34 | 40 |

The [price vectors](extension/ten.json) use the ordering of coordinates followed by the displayed ordering of the core. The [full replay](replay.py) checks every one of the 32,768 masks for both rows. It omits masks hitting a core type zero times or four times, since the former leave a pair uncovered and the latter alone need three surplus units.

In the general case suppose the count for column j lies in [lⱼ,uⱼ], with resource vector cⱼ and remaining capacity vector b. An upper bound on D times the number packed is

    D·Σlⱼ + p·(b−Σlⱼcⱼ) + Σ(uⱼ−lⱼ) max(0,D−p·cⱼ).

This follows by charging every unit above the lower bound its price and allowing the largest possible deficit on each underpriced column. A negative remaining capacity also certifies failure. Integer count splits at k cover both x≤k and x≥k+1. The OR-Tools solver suggests prices and splits. The checker uses Python integers exclusively and recomputes the allowable masks from the fixed types.

## Shrinking masks and exhaustive splits

Positive intersection constraints and a lower bound on rank admit inclusion-minimal submasks. Replacing each true mask by a legal minimal submask can only decrease coordinate and excess usage. Shrinking may lose intersections between two residual masks, so feasibility in the relaxation alone does not give a cover. The count of any one nonempty shrunken mask is at most twelve because every copy uses one of its coordinates. The checker represents all 32,768 subsets in one integer and finds minimal masks by single-bit deletions: in an upward-closed domain a nonminimal mask has a legal immediate predecessor.

For any cut S, either all residual points hit S, or at least one misses S. In the latter case all residual points hit the complement of S, since every residual point meets that witness (including the witness itself). These two children are exhaustive. The rank-aware variant also allows the rank floor of four.

For an exact doubled-type count, each remaining rank-four mask can occur at most once. The graded search retains *every* legal rank-four mask unshrunk and shrinks only higher-rank masks down to minimal transversals of rank at least five. The extra resource with cost |R|−4 has capacity twenty. Thus there are at most twenty higher-rank points. If the available singles plus twenty cannot reach the required residual count, the node closes. Branching on whether a particular rank-four point is present is exhaustive. When present, protect it with its full surplus budget (eight across all forty points, including its own three units). No rank-four row can have more than five units relative to other fixed physical points.

For the strengthened six-type proof, a group of mutually incompatible singles has total multiplicity at most one. Incompatibility follows from disjointness or excess larger than either point's remaining budget. A second inequality conditions on a single candidate a. For selected other singles b with positive excess e_b=|a∩b|−1 and total K=Σe_b, write h for a's remaining budget. Then

    (K−h) x_a + Σ e_b x_b ≤ K

whenever K>h. When a occurs its neighbors spend at most h; when absent the binary upper bounds suffice. The checker validates each such row, each clique and each rational bound independently. It deliberately rejects a corrupted optional cut and a corrupted ten-type price vector. At seven, six and five a null proof denotes an unfinished run unless an independent argument or a separate successful proof covers the class.

## Reproduction

Run `python -B replay.py` from this checkpoint directory for all catalogue, finite geometry, price, parity and population checks. Replay the parent checkpoint with `python -B ../verify_checkpoint.py` for the anchor result and the known sixteen-block construction. The scaled Lean theorem has its own [replay instructions](bipartite/LEAN-REPLAY.md).

For optional certificate regeneration install OR-Tools 9.14 in an isolated environment, then run the commands below from this directory. Write experiments to new output files to preserve the receipts. CPU time limits can change which branches finish. Integer proof replay has no timing dependency.

```text
python extension/prove.py enumeration/ten_line_representatives.json ten-rerun.json
python extension/graded.py enumeration/seven_line_representatives.json seven-rerun.json --seconds 12 --total 65
python extension/graded.py enumeration/six_line_representatives.json six-rerun.json --strong --seconds 30 --total 125
```
