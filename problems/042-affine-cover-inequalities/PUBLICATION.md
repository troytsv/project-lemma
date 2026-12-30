# Verification record for Paper 042

## Version 1.0.0 · 30 December 2026

Troy Valiyaparampil, [Affine set-cover inequalities and lower bounds for covering designs](paper/paper.pdf). [Citation](CITATION.cff) · [Release](https://github.com/troytsv/project-lemma/releases/tag/affine-cover-inequalities-v1.0.0) · [Earlier work](PRIORITY.md)

Given a nonnegative fractional cover of $m$ points with mass $L$, the minimum unit-cost integral cover satisfies $21R\le20L+4m$. The resulting rank-four factor $12/7$ is sharp. The higher affine inequalities imply $C(2000,1900,37)\ge105$ and, with point reductions, $C(2000,1900,100)\ge3744$. Neither is an assertion of exactness.

The [39 formal statements](Statement.lean) include the recurrence, the two regular-family implications, the equality examples and the numerical lower bounds. The [proof guide](formal/README.md) maps the statements to their proofs. The [finite checks](verification/README.md) reconstruct the examples and table. The degree-split comparison uses a separate external statement.

The local clean replay with Lean 4.36.0 compiled 91 modules and audited 822 declarations. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`. The altered-statement checks include 129 kernel type mismatches, five direct refutations and 15 structural checks, counting repeated tests. The [proof guide](formal/README.md) identifies the three upstream Mathlib modules supplied separately in the Windows check.

This is a preprint. No independent human peer review is recorded. [Contributions and licenses](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md)
