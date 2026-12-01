# Reproduction

Use the repository's Lean 4.36.0 toolchain and the exact dependencies from `problems/001-mills-number-14/formal/lake-manifest.json`. Problem 004 imports Mathlib and its own modules. From that Lake directory run the following with Python 3.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Data.ZMod.Basic Mathlib.Data.Finset.Max Mathlib.Data.Finset.NAry Mathlib.Data.Finset.Prod Mathlib.Data.Fintype.Pigeonhole
lake env python3 -B ../../004-sparse-critical-sumsets/formal/replay.py
```

The script compiles six modules into an empty directory with warnings treated as errors. The gate checks three exported propositions against an independently written specification and reports all transitive axioms for both sides. The specification uses Cartesian products and a nonzero common difference. The proofs use unions of translates and the midpoint equation.

`IntegerExpansion.lean` proves the integer bound by disjoint translates, parity, and descent. `Rectify.lean` gives a small simultaneous integer lift by pigeonholing and proves that distinct lifted reflections cannot coincide modulo p. `Critical.lean` formalizes the diagonal-defect argument at arbitrary set size, following Li–Long–Liang §4 and the development for Project Lemma Problem 003. `Problem004.lean` joins these arguments. All three theorems hold for the full parameter ranges in `Specification.lean`.

From the numbered problem directory run `python3 -B check_examples.py` for the independent finite controls. They enumerate 3,824 integer examples, check 24 complete integer lifts, and exhibit a set violating the bound if progression-freeness is removed. The universal results use the analytical Lean proofs.
