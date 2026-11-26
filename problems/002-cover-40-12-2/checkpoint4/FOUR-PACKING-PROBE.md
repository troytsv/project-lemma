# Exact-four bitset packing probe

The search fixes the eight doubled copies in each normalized core and
tries to select twelve distinct residual low masks. Such a selection is
necessary in any exact-four cover, since it has at least twenty low points.
The probe uses only necessary conditions on the selected low rows. It does
not place high rows.

| Core | Result | CPU seconds | Search nodes | Initial candidates |
|---|---|---:|---:|---:|
| 1, common pencil | Exhausted | 0.203 | 17,750 | 225 |
| 2, three concurrent | CPU limit | 20.797 | 1,582,336 | 312 |
| 3, no three concurrent | CPU limit | 8.000 | 657,664 | 327 |

The first run used a 21-second aggregate limit and exhausted the first
core before reaching the limit in the second. The second run used the
remaining eight seconds for the third core with the stronger options.
The aggregate measured search time was 29.000 process CPU seconds.

## Search rules

- Keep candidate bitsets partitioned by their remaining individual
  excess budget. A chosen singleton moves each retained candidate down
  by the excess of its intersection. Candidates missing the chosen row
  or overspending either row disappear.
- A protected row must have enough candidates meeting it once plus
  enough spare excess to supply the remaining population. In addition,
  candidates meeting all anchors exactly once and the sum of the four
  anchor budgets together bound the residual count.
- A second distinct triple partner is forbidden. When a triple partner
  appears, cap the low loads on the two differing coordinates at four
  (two if one endpoint is doubled) and forbid any mask containing both.
- A greedy partition of the candidate graph into independent classes
  can bound the number of masks selectable together. With the stronger
  option, the compatibility graph also imposes both candidates'
  remaining budgets against the core and the sum of their costs to each
  core row.

At a prefix, a coordinate cell consists of all columns with the same
signature on the doubled representatives and already selected masks.
Permutations within such a cell fix every chosen row. Represent the
next mask by choosing the smallest available coordinates in each cell.
This branch rule follows by considering the lexicographically least
ordered mask tuple in the orbit of a full selection. Moving its earliest
noncanonical mask to a smaller one fixes the prefix and would decrease
the tuple, including after re-sorting the remaining masks.

The stronger option also compares the first mask under all permutations
of the four doubled representatives that preserve the multiplicities of
their 16 column signatures. It never enumerates within-cell permutations.
All 24 row permutations were available in the third core and left 12
root representatives. This did not make the whole third case economical
within its time limit.

The optional trade flag requires an upper bound of five doubled types
in a full cover. A collision of pairwise bit-packed column
sums gives an incidence-preserving exchange from two distinct residual
singletons to two other residual singleton types. The exchange would
increase the doubled count by two. This option was disabled in both
reported runs.

## Replay and scope

Run from this directory:

```text
py -3 -B four_packing_probe.py --seconds 21
py -3 -B four_packing_probe.py --case 3 --stronger --seconds 8
```

The reproducible exclusion is the 17,750-node result for the first core.
The other two results locate the size barrier in this particular search.
The existing conventional searches for all three cores remain separate
evidence. The probe emits counts and a possible surviving selection. It
has neither an independent certificate checker nor a Lean theorem.

## Fixing an actual singleton

`CoverForty.CoreExtend.exact_four_marked` in `FourColored.lean` transports a physical singleton along
with the four doubled types. This gives six possible marked layouts.
Fixing that singleton before choosing eleven further low singletons
changes both the initial incidence budgets and the permissible symmetries.
Only permutations fixing the marked singleton are used.

Each row below is a complete conventional run with the stronger coloring
and the two-for-two trade test disabled. The search used 8.078125 CPU
seconds in total. The two-for-two test was also exercised separately.

| Layout | Initial candidates | Nodes without trades | Nodes with trades |
|---|---:|---:|---:|
| 1 | 204 | 15,249 | 15,249 |
| 2 | 144 | 4,957 | 4,957 |
| 3 | 217 | 146,056 | 145,833 |
| 4 | 225 | 265,972 | 263,208 |
| 5 | 219 | 147,482 | 146,855 |
| 6 | 213 | 258,836 | 257,713 |

Replay `python -B four_packing_probe.py --marked-layout N --stronger --seconds 20`
for N from 1 through 6. Add `--trade` to replay the second column of node
counts. The two JSONL files preserve all counters. These are feasibility
measurements for a future certified checker. Only the reduction to these
six layouts and the physical marked-root interface have been checked by Lean.
