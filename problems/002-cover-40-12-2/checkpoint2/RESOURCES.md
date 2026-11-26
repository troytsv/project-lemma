# Computational resource ledger

This checkpoint had a 900-second aggregate local CPU budget. The first checkpoint's work is accounted separately. The prover and constructive solvers used one solver thread.

| Measured process work | CPU seconds |
|---|---:|
| Basic extension over ten, nine, eight, and a four-line pencil | 21.203125 |
| Rank-preserving extension over nine through five | 43.812500 |
| Preliminary affine branching | 5.250000 |
| Exact-count branching over seven, six and five | 64.078125 |
| Strengthened six-class run | 86.625000 |
| Constructive CP-SAT, 39 pools | 41.093750 |
| **Subtotal from saved search receipts** | **262.062500** |
| Scaled Lean theorem, three timed attempts | 31.875000 |
| Fresh independent scaled Lean replay | 9.875000 |
| New population/parity arithmetic Lean module | 7.578125 |
| **Measured subtotal before separate probes and replays** | **311.390625** |

Read per-class CPU fields in `extension/*.json`; the constructive total is the top-level `cpu`. Catalogue generation plus its independent check measured 1.438 seconds in the enumeration run. The complete extension-certificate checker took 2.75 seconds on its first strengthened replay. Additional calculations included a duplicate failed Lean run without a timer, repeated integer and geometry checks, earlier catalogue iterations, the population checks, and interpreter startup. Accounting for these gives an estimate of six to seven CPU-minutes overall. The host lacked a single cumulative process-tree meter for this session. The exact aggregate cannot be reconstructed. Wall time includes source research, model reasoning and documentation.

Standard-library replay needs Python 3.10 or later. The search environment used OR-Tools 9.14 and the formal checks used Lean/mathlib 4.36.0. To replay the two arithmetic consequences in Population.lean, use the environment setup in [the scaled Lean receipt](bipartite/LEAN-REPLAY.md) and replace the source argument with `project-lemma/problems/002-cover-40-12-2/checkpoint2/low-count/Population.lean`. Both theorems printed exactly `[propext, Classical.choice, Quot.sound]`. That module checks consequences of the displayed incidence and moment hypotheses. Their derivation from a covering is the mathematical proof in this directory. No external computing service or paid API was used.
