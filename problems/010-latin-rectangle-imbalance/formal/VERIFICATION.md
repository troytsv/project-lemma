# Verifying the Latin rectangle bound

From Problem 001's pinned formal directory, run

```sh
lake exe cache get Mathlib.Tactic Mathlib.Algebra.BigOperators.Intervals Mathlib.Algebra.BigOperators.Fin Mathlib.Data.Rat.Cast.Order
lake env python3 -B ../../010-latin-rectangle-imbalance/formal/replay.py
```

The replay builds four modules in a fresh output directory with Lean 4.36.0 and warnings treated as errors. It checks the complete types and transitive axioms of the finite inequality and its fixed-row asymptotic consequence. The finite contract expands the distance, comparison value and sum over unordered distinct symbols. The second contract quantifies over every sufficiently large column count and every Latin rectangle of the given positive row count. Positive rational tolerances suffice for the usual real limit-inferior formulation. [Statement contracts](theorem-contracts.json) · [Physical definition](Rectangle.lean)

The independent Python check reads ordinary rows, inverts their symbol positions and uses only integers. It checks every normalized two-row rectangle for two through eight columns, and additional cyclic rectangles with up to 31 rows. [Checker](../check_examples.py) · [Control results](../solution/controls.txt)
