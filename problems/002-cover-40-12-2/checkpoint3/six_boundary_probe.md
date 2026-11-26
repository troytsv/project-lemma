# Combined six-core boundary probe

The third six-core representative gives the smallest tree. The conventional search closes it in 61 nodes, including one rank-five boundary leaf. The first and second representatives close in 493 and 1,153 nodes. Each tree covers every rank-four population of at least twenty under the exact-six hypothesis.

| Six-core representative | Singleton pool | Core automorphisms | Nodes for at least 21 lows | Combined nodes | Rank-five leaves |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 72 | 48 | 141 | 493 | 15 |
| 2 | 102 | 36 | 559 | 1,153 | 4 |
| 3 | 111 | 1,728 | 35 | 61 | 1 |

The search uses the existing coordinate automorphisms and incompatible-bin rule. It adds the triple-matching predicate to the ordinary intersection, excess, and coordinate checks. Light-block restrictions are optional. Leaving them out gives the same node counts and zero survivors in all three representatives.

The combined tree branches until it has eight singleton low rows alongside the twelve doubled copies, or until a count or bin bound rules out eight. At each eight-singleton leaf the live pool is empty after local pruning. A complete low set represented by that branch therefore contains exactly twenty points. Its remaining twenty points all have rank five.

The boundary test enumerates eligible five-sets. Each must meet every low type, respect its remaining excess, and use coordinates with residual capacity. The first representative has twelve leaves with no eligible five-set, two with unpayable low excess, and one with an underfilled coordinate that no eligible five-set uses. The second has two leaves with no eligible five-set and two with unpayable excess. The third has one leaf at which all 111 eligible five-sets contain coordinate 11. The block would need twenty high points although it has only four slots left.

The third representative includes a regression control with the coordinate-avoidance test omitted. It leaves one boundary sample with singleton masks `[2256,2352,6147,10243,2632,2820,3112,3204]`. This sample satisfies the other tested boundary conditions. The avoidance test closes it without light-block restrictions.

Run the three representatives from this directory with `py -B six_boundary_probe.py --representative 1 --seconds 10`, changing the index to 2 and 3. The combined modes used 0.094, 0.250, and 0.281 process CPU seconds. All modes, including the control, used about 2.03 process CPU seconds. The script measures conventional search results and does not export or kernel-check a tree. The reusable boundary predicates are proved in [SixBoundary.lean](../formal/SixBoundary.lean).
