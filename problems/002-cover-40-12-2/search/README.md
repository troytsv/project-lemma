# Research replay and CPU record

Four searches tested whether fifteen blocks could suffice. The [final proof](../solution/README.md) establishes that sixteen are necessary.

| Program | Measured CPU seconds | Preserved scope |
|---|---:|---|
| complete.py | 43.296875 | Complementary hitting constraints from 28 input supports, 60 nodes per start |
| augment.py | 120.000000 | Expanded pools of mutually compatible incidence types |
| repair_blocks.py | 95.406250 | Entire-column completion with frozen exterior columns |
| free_interior.py | 135.000000 | Unrestricted interior memberships over specified exterior families |

Each program writes its own JSON receipt. The two archives of inputs are `source-supports.json` and `repair-seeds.json`, extracted from the discovery campaign's `cover/weights-inputs.json` and `cover/weights-750000.json`. Point memberships are masks with zero-based block indices. For reproducibility, the solver programs use OR-Tools 9.14.6206 under 64-bit Python 3.12. All CP-SAT runs use one search worker. The frontier uses necessary relaxations, then branches on complementary hitting constraints. Any solution must still pass a direct pair check. A timeout or depth/budget cap leaves an open node.

The following commands are representative full replays. Use a Python environment containing the specified solver for research generation. The independent checker needs Python's standard library only.

```text
python complete.py --cpu 115 --output first-run.json
python augment.py 120
python repair_blocks.py 95
python free_interior.py 135
python plane.py
python reservoir.py 110
python plane_frontier.py 85
python certify_plane.py 115
python verify_plane.py
python cyclic.py 150
python doubled_pair.py
```

The time arguments for search are process CPU ceilings inside the search loop. The next iteration can overrun slightly. Wall-clock-limited subsolves may finish differently on another machine. The independent checks establish exactly the statements in the checkpoint regardless of the search trajectory. The json witnesses in `plane-run.json` have 39 points.

The additional measured runs include 10.42 s for the doubled-pair pilot, 4.19 s for the projective frontier, 4.67 s and 4.70 s for two generations of its certificate, 1.17 s for the related projective expansion and roughly 2.5 s in the residual-row relaxations. A clean independent plane check used about 1.4 s. The final Lean replay reported 15.52 process CPU seconds for the two files combined. The other small arithmetic runs used less than one second apiece. Each main receipt records its CPU time. Startup, research reading, reasoning and development iterations were not continuously metered. The mechanism used to find the cross-pair theorem is preserved in the marked-row and price programs. Its final proof only needs integers and the sum of nine squares.

The original plane solver produces neither an unrestricted negative result nor a privileged claim of priority. The [integer certificate](plane-certificate.json) is an independently reproducible exclusion for the projective exterior. The [rank-four proof](../RANK-FOUR.md) supersedes the weaker candidate LP and the early partially intersecting doubled-type search.
