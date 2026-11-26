# Four doubled types and the remaining marked layouts

Lean 4.36.0 proves that a fifteen-block pair cover on forty points with capacities at most twelve has at most four doubled rank-four types. In a full cover it has at least two. The independent statement of the marked reduction quantifies over the full covering and its original points, then exhibits one permutation of the block coordinates and five different points. [Cover bound](FourBound.lean) · [Marked reduction](MarkedCases.lean) · [Independent formulation](PublicationSpec.lean)

| Number of doubled types | Marked five-row layouts | Which rows are doubled |
|---:|---:|---|
| 2 | 8 | First two |
| 3 | 8 | Last three |
| 4 | 6 | First four |

The three-double case marks the complementary singleton pair. At four doubles there are fifteen possible singleton positions over three viable unmarked layouts. Explicit permutations transport these to six layouts. The original cover must realize at least one listed layout. Distinct possible choices of five points in a single cover need not determine the same layout. The primary theorem requires a verified contradiction for every remaining layout or another universal exclusion. [Two and three doubles](MixedFiveMark.lean) · [Four doubles](FourColored.lean) · [Gate theorem](MarkedContract.lean)

## Exact five

The preceding review had eliminated the first (packing) and second (parity) of four representatives. Both remaining representatives now have complete pruning certificates. They use the realized low singleton population, coordinate permutations, cardinality and independent-class bounds. Neither tree reaches a rank-five boundary leaf. The proof applies even when the low population is larger than twenty. [Earlier exclusions](FiveSurvivors.lean) · [Third](FiveThird.lean) · [Fourth](FiveFourth.lean) · [Full theorem](FiveBound.lean)

| Representative | Tree nodes | Coordinate maps used | Pruning queries | Measured generator CPU |
|---|---:|---:|---:|---:|
| 3 | 3,877 | 52 | 34,268 | 2.781 s |
| 4 | 7,351 | 42 | 56,485 | 5.250 s |

From the Problem 002 directory run `python -B checkpoint3/six_packing_tree.py 3 --doubles 5 --output DIR` and repeat for 4, using an existing output directory. Compare the emitted Data, numbered Check and Checked modules against the committed sources. The third data module compiled in 129.20 seconds, its 16 batches and aggregation in 732.73 seconds. The fourth data module, 29 batches and aggregation took 1,403.59 seconds together. These are elapsed times for the respective commands and some ran concurrently. The roots, proof of the checking algorithm, physical exclusions and global theorem were independently compiled by the primary Lean implementation using only the standard permitted axioms. This incremental verification is distinct from a cold rebuild or an alternate kernel replay of the new bound.

## Padding and exchange

A set of at most 28 protected points leaves at least twelve available points outside it. For each block, add ordinary points outside the protected set until its size is twelve. Membership in each block is unchanged for every protected point. Choose two representatives per doubled type. The verified bound of six at capacity twelve makes at most twelve points sufficient. All old doubled types survive, although new ones can be introduced. Applying the full-cover bound gives four for arbitrary block capacities. Combining this with coordinate-balanced singleton transfers gives the rule d + k ≤ 4 for k distinct fresh recipients in any physical cover. A two-for-two transfer therefore excludes populations at d = 3 and 4. [Protected points](ProtectedPadding.lean) · [Exchange bound](FourBound.lean)

## Testing smaller proofs

The physical root lemma `SixPacking.marked_root_possible` includes every prescribed singleton and retains all residual singletons from the original covering. The six conventional four-double bitset runs finished without the trade rule in 8.078125 cumulative CPU seconds. The independent marked pencil calculation needed 1,135 symmetry-reduced nodes and 195,398 nodes with symmetry bypassed. A relaxed positive control exposed an unsound rule dropping other members of an included orbit. The corrected search preserves these members. None of these new run counts enters the Lean covering bound. [Six-layout results](../checkpoint4/FOUR-PACKING-PROBE.md) · [Pencil controls](../anchor/pencil_probe.md)

The two- and three-double probes allotted two CPU seconds per layout. They exhausted one of eight layouts at two doubles and two of eight at three doubles. The other thirteen hit their limits. These evidence levels leave all 22 marked exclusions outstanding in Lean. [Mixed probe](../checkpoint4/mixed_marked_probe.py) · [Receipts](../checkpoint4/mixed-marked-probe.jsonl)

The publication inventory has 28 statements. The restricted audit verifies 25. The complete gate fails on the universal fifteen-block contradiction, the exact covering number and the all-scales classification. The sixteen-block witness covers all 780 pairs. The scaled bipartite theorem, including the nine-block rigidity when three divides the scale, and the family classification outside scale four have already passed their independent statement checks.
