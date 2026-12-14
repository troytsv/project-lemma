# Five-point reflection growth and the restricted-sum endpoint

For a progression-free set B of five residues modulo a prime p, count all values 2b − c for b and c in B. The diagonal b = c contributes the five original points. The count is at least 16 for p = 17 and at least 17 for every other prime. There is no such set for p ≤ 13.

| Prime | Set | Distinct values |
| --- | --- | --- |
| 17 | {0, 1, 3, 7, 8} | 16 |
| 19 | {0, 1, 3, 4, 9} | 17 |
| 23 | {0, 1, 3, 4, 11} | 17 |

The [Challenge](FivePoint004Comparator/Challenge.lean) asks for the bound, existence of examples with these counts and the following application. The [Solution](FivePoint004Comparator/Solution.lean) combines the released proofs, using [these explicit witnesses](FivePoint004/FiveSmall.lean).

## Restricted sums

Let A and B have sizes k and 5. If k + 10 ≤ p + 1 and there are exactly k + 3 sums a + b with a ≠ b, then the unrestricted sumset cannot have size p − 1. This applies even if A = B. Neither set needs a progression hypothesis. At the forbidden endpoint, the defect argument of [Li, Long and Liang, Theorem 4.8](https://arxiv.org/abs/2609.10148v4) forces B to be progression-free and allows at most 14 reflections.

[Zhang and Li, Theorem 1.1 and Table 1](https://arxiv.org/pdf/2609.23343v1#page=4) already exclude the endpoint for distinct sets under the size condition. For identical five-point sets the necessary equality would give p = 14. Priority for the sharp reflection bounds remains undetermined.

## Reproduction

This package covers Theorems 1 and 2 of [Paper 004](https://troytsv.github.io/project-lemma/papers/004/). The uniform cutoff for arbitrary set sizes is outside the comparison. From this directory with Lean 4.36.0, run

```sh
lake exe cache get Mathlib.Tactic Mathlib.Algebra.Field.ZMod Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.Finset.Prod
lake build FivePoint004Comparator.Challenge FivePoint004Comparator.Solution
```

The standalone exercise produces one expected warning. Its Solution imports the proof separately. The [published data](https://github.com/troytsv/project-lemma/tree/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/004-sparse-critical-sumsets/formal) are split between [shared](FivePoint004/SharedData.lean) and [disjoint](FivePoint004/FiveReflectionData.lean) collision templates. The second imports the first to reuse nodes. All 10,119 node definitions retain their original order and values, with public visibility for kernel reduction.
