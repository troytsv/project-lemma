# Reproducing the verification

Use the Lean 4.36.0 toolchain and the exact Lake manifest in Problem 001. From its formal directory run the two commands below. The first command obtains Mathlib objects for the imports. The second compiles all six local modules into a fresh temporary directory and compares the five exported theorem types with the specified contracts. A nonzero exit or forbidden transitive axiom fails verification.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Data.ZMod.Basic Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Data.Matrix.Mul Mathlib.Basic.Real.Basic
lake env python3 -B ../../006-nut-graphs-order-19n/formal/replay.py
```

Geometry proves the full-automorphism orbit counts. Cycle proves the two needed odd-cycle recurrences. Layer proves uniqueness of the two-layer kernel. Spectrum derives the physical adjacency equations and proves both directions of the real-kernel characterization. The independent specification uses the adjacency sum of an arbitrary finite simple graph and its actual undirected edges. Problem006 constructs the graph with the certified order and establishes every listed instance. [Contracts](theorem-contracts.json) · [Independent definitions](Specification.lean)

From the numbered problem directory, run `python3 -B check_examples.py` for the independent finite controls. The program builds the actual adjacencies, verifies a full-support integral null vector, measures rank modulo 101 and traverses vertex and edge orbits under explicit generators. Degree pairs distinguish all three edge types. It checks orders 57, 95, 133, 171 and 209. The universal proof uses no search certificate. [Control receipt](../solution/controls.txt)
