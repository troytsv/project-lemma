# Reproducing the four-point result

The independent specifications in `Specification.lean` define the sumsets by existential membership of residues. `StatementBridge.lean` identifies these with the executable finite-set constructions. `Problem003.lean` exports the top-band theorem, the reflection expansion for all primes at least 17, and the sharp four-point example modulo 17. The [clean gate log](VERIFICATION.log) records all nine local modules and all three independently specified propositions, including the axiom audit of each side.

Use Lean 4.36.0 and the exact Mathlib revision in `problems/001-mills-number-14/formal/lake-manifest.json`. None of the proofs imports a Problem 001 theorem. From that Lake directory, run the following with Python 3. On Windows, pass the absolute path of a Python executable in place of `python3` if using the Python launcher.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Algebra.Field.ZMod Mathlib.Data.Finset.Union Mathlib.Data.Nat.Factorial.Basic
lake env python3 -B ../../003-four-point-restricted-sums/formal/replay.py
```

The replay creates an empty temporary build directory, compiles each Problem 003 module with warnings as errors, and invokes the shared theorem gate. Lean checks the linear-relation certificate with kernel reduction. Each fork uses eight candidate outputs and includes all 28 pair collisions. A leaf gives an integer linear combination forcing a forbidden equality. Its multiplier is invertible in every allowed characteristic. The tree has 102 forks and 2,755 leaves. Its Python generator and the choice of branches are outside the trusted proof.

Run `python3 -B check_reflections.py` from the problem directory for the independent conventional argument. It verifies two affine families, 26 rational parameter cases and 19 exceptional parameter–prime pairs. The [ordinary proof](../proof.md) explains why all other characteristics and parameters are covered.
