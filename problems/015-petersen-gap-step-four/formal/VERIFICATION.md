# Formal verification

From this directory, with Lean 4.36.0 and the dependencies in `lake-manifest.json`, run

```sh
lake exe cache get Mathlib.Tactic Mathlib.Combinatorics.SimpleGraph.Basic Mathlib.Data.ZMod.Basic Mathlib.Data.Nat.Basic
lake env python3 -B replay.py
```

The replay builds six modules into an empty temporary directory and invokes the repository’s contract checker. The archive contains byte-identical copies of `Splice.lean`, `Window.lean` and `Physical.lean` from Problem 008. These define both layers of the physical simple graph and characterize an open-neighborhood range by attainment and an upper bound on every ordered difference. [Upstream source](https://github.com/troytsv/project-lemma/tree/petersen-gap-labellings-v1.0.0/problems/008-petersen-gap-labellings/formal)

| Contract | What Lean checks |
| --- | --- |
| `StepFour.gapNumber` | The least $q$ admitting a gap labelling of the physical $P(n,4)$ is three at every $n\ge9$. |
| `StepFour.constantOuter` | A physical three-label labelling exists with every outer vertex labelled zero for $n\ge9$ outside $\{9,12,17\}$. |
| `evenStep_noTwo` | For any positive even $k$ with $2k<n$, no $q\le2$ admits a gap labelling. |
| `insertion_windows` | Under the matching-prefix condition, every new cyclic window occurs in the old word, for arbitrary alphabet, span, period and length. |
| `extendByPeriod` | At any positive step, any number of insertions preserves accepted gap windows, the matching prefix, and membership in the old alphabet of letters. |

The clean replay passed all five type and transitive-axiom checks with warnings treated as errors. The two physical conclusions use only `propext`, `Classical.choice` and `Quot.sound`. The other three use only `propext` and `Quot.sound`. The finite checks reduce in the kernel. [Contracts](theorem-contracts.json) · [Step-four proof](Problem015.lean) · [Insertion proof](PeriodInsertion.lean) · [Even-step lower bound](EvenStep.lean)

The independent graph checker runs with `python3 -B checks/check_words.py` from the problem directory. It tests 507 orders, including every order from 9 through 512, and two invalid labellings. The universal conclusion follows from the Lean proof.
