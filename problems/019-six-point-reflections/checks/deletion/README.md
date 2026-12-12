# Offline deletion checks

From the problem directory, run `python -B checks/deletion/run.py` with Python 3.10 or later and assertions enabled. This uses the Python standard library and the supplied data. The runner writes regenerated records and altered inputs to a temporary directory.

- A–C. The independent checker verifies cut coverage, crossed affine lines, literal five-point deletions and all characteristic profiles. It compares the computed records with the saved ones after excluding elapsed CPU time. It also checks aliases and the effect of changing the skipped pairs. The runner matches the coordinate templates, cut data, designated forbidden pairs and triples, crossing lifts and candidate rows to the corresponding Lean literals. Each chart rejects a changed crossing key.
- D. A separate reconstruction computes candidate intersections and profiles. A refinement compares the pruned lines and translated lifts with the supplied data. The runner matches the chart template, line lists, registered pairs and crossing lifts to Lean and rejects a changed translation.
- E. The runner reads the Lean certificate's lists and checks the equality-line coverage and all 138 keyed intersections. It then recomputes the original set and all six deletions for 133 representatives in characteristic zero and each prime characteristic from 29 through 139. The integer checks cover larger characteristics because every reflected value lies in `[-47,94]`. A changed candidate label fails its crossing test.
- Direct controls. The runner scans all six-point sets containing 0 and 1 over each prime field below 29, which covers every affine class. It independently evaluates the sharp witnesses in characteristics 37 and 43 and rejects a changed witness with a progression.

The chart checks cover the finite certificate data and physical sets. The Lean proof supplies the structural reduction of a general input to the chart and low-characteristic cases.
