# Four-point reflections and restricted sums

For a quartet B, reflect each member c across each other member b. There are twelve ordered choices. If B contains no nontrivial three-term arithmetic progression and the field has prime order p ≥ 17, at least eight of the resulting residues are distinct. At p = 17 the quartet {0, 1, 3, 11} gives exactly {2, 4, 5, 6, 8, 12, 14, 16}.

The [Challenge](FourPoint003Comparator/Challenge.lean) states the bound, this sharp example and the restricted-sum application in a single conjunction. Its only import is a Mathlib module. The [Solution](FourPoint003Comparator/Solution.lean) combines the three released proofs. [StatementBridge](FourPoint003/StatementBridge.lean) identifies the membership tests with the finite-set computations. Lean checks the reflection certificate by kernel reduction.

## The sumset application

Let A have k ≥ 7 elements and B have four. Assume k + 8 ≤ p + 1 and that exactly k + 2 sums a + b occur with a ≠ b. If the ordinary sumset had size p − 1, the defect argument of [Li, Long and Liang, Theorem 4.8](https://arxiv.org/abs/2609.10148v4) would force all the reflections into just seven places outside A. This contradicts the bound.

[Zhang and Li, Theorem 1.1 and Table 1](https://arxiv.org/pdf/2609.23343v1#page=4) already imply this endpoint. Here the reflection argument supplies a separate proof. Historical priority for the reflection bound remains undetermined.

## Reproduction

From this directory with Lean 4.36.0, run the following commands. The committed manifest pins Mathlib and its dependencies.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Algebra.Field.ZMod Mathlib.Data.Finset.Union Mathlib.Data.Nat.Factorial.Basic
lake build FourPoint003Comparator.Challenge FourPoint003Comparator.Solution
```

The exercise in the Challenge produces one expected warning. The Solution imports no Challenge. The [published sources](https://github.com/troytsv/project-lemma/tree/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/003-four-point-restricted-sums/formal) supply all nine proof modules. This port qualifies imports, adds public module headers and exposes the certificate nodes. The witness values and proof steps are unchanged.
