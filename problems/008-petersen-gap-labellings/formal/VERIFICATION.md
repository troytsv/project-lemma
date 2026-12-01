# Reproducing the verification

From Problem 001's pinned formal directory, run the following commands. The replay builds all six local modules in an empty output directory under Lean 4.36.0 and audits the two independent statement contracts and their transitive axioms.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Combinatorics.SimpleGraph.Basic Mathlib.Data.ZMod.Basic Mathlib.Data.Nat.Basic
lake env python3 -B ../../008-petersen-gap-labellings/formal/replay.py
```

The formal graph has two copies of the cyclic group of order (n), joined by spokes. Within the two layers the edges have step one and step (k). The gap at a vertex is the greatest attained difference between labels on its neighbors. The contracts assert that three is the least palette size on this graph. The lower bound follows around the odd outer cycle. [Definitions](Physical.lean) · [Contracts](theorem-contracts.json)

The universal proof reduces the base strip to 63 checked positions and preserves local conditions as the cycle grows. The fixed-step proof replays 39 finite label words in the kernel. Run `python3 -B check_examples.py` in the numbered directory to rebuild graphs independently and test the words, extended strips and negative controls. [Checker](../check_examples.py) · [Controls](../solution/controls.txt)
