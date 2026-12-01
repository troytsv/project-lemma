# Reproducing the verification

From Problem 001's pinned formal directory, run the following commands under Lean 4.36.0. The replay compiles every numbered module into a fresh temporary directory. The last step compares the four declarations to exact maximum-length statements and checks their transitive axiom dependencies.

```sh
lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Tactic
lake env python3 -B ../../009-zebra-paths/formal/replay.py
```

The formal path uses distinct coordinates in a finite rectangle and the two allowed coordinate displacements. Each maximum includes existence at the stated length and exclusion of every greater length. The integer proof closes a putative path through one extra vertex. Each nontrivial cut is crossed at least twice and each cycle vertex has two neighbors. Summing the weights contradicts the total available positive edge capacity. [Path definition](Path.lean) · [Weighted inequality](CycleBound.lean) · [Contracts](theorem-contracts.json)

From the numbered problem directory run `python3 -B check_examples.py`. It reconstructs every legal edge by squared Euclidean distance, checks the four paths, and independently evaluates all supplied integer inequalities, including every possible single-square omission on 5×13 and 15×9. [Integer certificates](../solution/certificates.json) · [Control receipt](../solution/controls.txt)
