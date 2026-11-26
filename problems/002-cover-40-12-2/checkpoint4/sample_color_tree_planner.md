# Color-tree certificate pilots

Both complete pilots fix doubled masks 212, 263, 537, and 1121, singleton mask 170, and one required extra rank-four singleton. Each tries to exclude ten additional distinct rows. The initial pool contains all 285 four-subsets of the 15 columns that meet the five fixed types and differ from those types and the required row. The pool and initial prefix are emitted explicitly in Lean. The prefix retains both physical copies of each doubled row.

At a node the planner first tests each candidate against the prefix. It forms a compatibility graph on the surviving candidates by testing pairs with that prefix. Its deterministic independent-set heuristics try several vertex orders, prefer keeping large classes, and leave at most `need - 1` classes. The remaining live masks become the exceptions. The child for exception `x` receives all live masks other than exceptions at most `x`, exactly as in `TwentySampleColorTree.check`. The planner applies no axis pruning or symmetry. A separate Python implementation evaluates the Lean numeric tests on the expanded list of copies and replays the entire tree structurally.

| Required mask | Initial live | Root exceptions | Nodes | Deepest child | Generated module |
| ---: | ---: | ---: | ---: | ---: | --- |
| 54 | 72 | 9 | 30 | 3 | `TwentySampleColorPilot54Data.lean` |
| 6273 | 111 | 26 | 65 | 3 | `TwentySampleColorPilotData.lean` |

Every certificate passed the Python replay. The controls recover a planted solution, exhaust a small independently enumerated example, and reject two malformed trees. They also test the least-exception pool rule and reproduce seven examples from the Lean numeric modules. The generated modules are certificate data. This pilot did not perform Lean kernel reduction on either tree.

## Four further required masks

All unrestricted runs use the same 285-candidate domain and a target of ten additional rows. They passed the independent Python replay without any orbit exclusions. The bounded planner uses a 30 CPU-second cutoff. The recorded CPU time includes the replay after the planner returns.

| Required mask | Initial live | Root exceptions | Nodes | Depth | CPU s | Lean source bytes after splitting |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2092 | 134 | 50 | 947 | 5 | 22.30 | 210,149 |
| 2352 | 125 | 45 | 649 | 4 | 16.69 | 146,743 |
| 928 | 133 | 68 | 1,269 | 5 | 31.13 | 272,023 |
| 1920 | 117 | 61 | 1,005 | 5 | 21.88 | 209,465 |

The restricted variants use the same interval and omit exactly the full fixed-layout orbits of the indicated representatives. They require those masks to be unavailable independently of the tree. Certificates for later roots are therefore conditional on the earlier exclusions.

| Required mask | Omitted orbit representatives | Pool | Nodes | Depth | CPU s | Result |
| ---: | --- | ---: | ---: | ---: | ---: | --- |
| 2092 | 6273 | 279 | 930 visited | 4 | 18.00 | Cutoff |
| 2352 | 6273, 2092 | 267 | 306 | 4 | 8.03 | Complete |
| 928 | 6273, 2092, 2352 | 243 | 133 | 3 | 4.09 | Complete |
| 1920 | 6273, 2092, 2352, 928 | 240 | 123 | 3 | 2.70 | Complete |

The column automorphisms may permute the four doubled types and must fix type 170. The planner groups columns by their five incidence bits. A permutation of the four doubled types is admissible exactly when it preserves the sizes of all signature cells. For each admissible permutation, the planner takes every choice of the required number of columns in each destination cell. This gives the following omitted sets.

| Representative | Orbit |
| ---: | --- |
| 6273 | `6273, 10369, 12417, 18561, 20609, 24705` |
| 2092 | `2092, 2098, 2122, 4140, 4146, 4170, 8236, 8242, 8266, 16428, 16434, 16458` |
| 2352 | `2352, 2376, 2596, 2626, 3084, 3090, 4400, 4424, 4644, 4674, 5132, 5138, 8496, 8520, 8740, 8770, 9228, 9234, 16688, 16712, 16932, 16962, 17420, 17426` |
| 928 | `928, 1416, 1666` |

For trees exceeding 100 nodes, the emitter writes each immediate child as a private Lean definition and puts local recursion and heartbeat options on every definition. Repacking the literal data does not change the checked tree. The four unrestricted modules use the `Pilot` namespace, and the three completed restricted modules use `Pilot.Restricted`.

From the workspace root:

```powershell
$root = 'project-lemma/problems/002-cover-40-12-2'
py -B "$root/checkpoint4/sample_color_tree_planner.py" --controls
py -B "$root/checkpoint4/sample_color_tree_planner.py" --required 54 --lean "$root/formal/TwentySampleColorPilot54Data.lean"
py -B "$root/checkpoint4/sample_color_tree_planner.py" --required 6273 --lean "$root/formal/TwentySampleColorPilotData.lean"
py -B "$root/checkpoint4/sample_color_tree_planner.py" --required 2092 --seconds 30 --max-nodes 5000 --lean "$root/formal/TwentySampleColorPilot2092Data.lean"
py -B "$root/checkpoint4/sample_color_tree_planner.py" --required 2352 --exclude-orbit 6273 --exclude-orbit 2092 --seconds 18 --lean "$root/formal/TwentySampleColorPilot2352RestrictedData.lean"
```
