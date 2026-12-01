# Formal verification

The Lean 4.36.0 toolchain and mathlib revision are pinned here. From this directory run the following commands with the upstream cache available.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Combinatorics.SimpleGraph.Basic Mathlib.Data.ZMod.Basic Mathlib.Data.Nat.Basic
lake env python3 -B replay.py
```

The replay rebuilds each local module in dependency order into an empty directory, treats warnings as errors, and checks the exact type and transitive axioms of each of the eleven release contracts. The imports from 008 and 015 define both physical layers, the three types of edges, and the range on the open neighbourhood. A range is attained by an ordered neighbour difference and bounds every such difference. This equals the maximum label minus the minimum label. The finite label type starts at zero. Translating labels by one preserves every gap.

The master theorem is `PetersenGap.Classification.gapNumber`. Its value function checks the two four-label exceptions, the two-label parity condition, and the residual value three. Individual contracts check all three branches, both physical transfers, large-order arithmetic, step two, diagonal transfer and the finite range. Small words and the two exceptional exclusions are reduced in the kernel. [Master statement](Problem016.lean) · [Exact contracts](theorem-contracts.json) · [Physical definitions](Physical.lean) · [Exceptional cases](KnownCases.lean)

From the problem directory run `python3 -B checks/verify.py`. This independent program uses explicit edge neighbourhoods, reads the 53 raw words, and tests all 1,324 bounded pairs. It also checks altered words, extended seeds, independent arithmetic choices and the two published exceptions. [Checker](../checks/verify.py) · [Word data](../checks/words.json)

