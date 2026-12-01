# Reproducing the verification

From the pinned Problem 001 formal directory, fetch the imports and run the clean replay. The six local source modules compile into an empty temporary directory under Lean 4.36.0. The final audit compares the two theorem types to independent statements and checks their transitive axiom dependencies.

```sh
lake exe cache get Mathlib.Tactic Mathlib.GroupTheory.SpecificGroups.Dihedral Mathlib.Data.Finset.Preimage Mathlib.RingTheory.Polynomial.Cyclotomic.Roots Mathlib.RingTheory.AdjoinRoot Mathlib.Algebra.BigOperators.Intervals Mathlib.Data.ZMod.Basic
lake env python3 -B ../../007-dihedral-difference-bases/formal/replay.py
```

The independent specification quantifies over every group element and forms the set of all possible cardinalities of a difference basis. The exact result says that 15 is the least member of that set for Mathlib's dihedral group with 49 rotations. The uniform theorem quantifies over all odd primes and all attainable cardinalities. [Specification](Specification.lean) · [Contracts](theorem-contracts.json)

From the numbered problem directory run `python3 -B check_examples.py`. The independent checker composes permutations of the polygon, compares the exact quotient set with the full group, and rejects every single-element deletion at each of the three test orders. [Checker](../check_examples.py) · [Recorded controls](../solution/controls.txt)
