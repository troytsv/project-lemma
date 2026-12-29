# Verification record for Paper 041

## Version 1.0.0 · 29 December 2026

Troy Valiyaparampil, [The cost of balancing free columns in constrained pairwise testing](paper/paper.pdf). [Citation](CITATION.cff) · [Earlier work](PRIORITY.md)

For every minimum suite size $N\ge 6$, the greatest possible cost of balancing all free binary columns in pairwise testing is $\lfloor(N-1)/3\rfloor$ additional rows. Requiring a common first one fits within the same budget. On the [six-test instance](paper/paper.pdf#page=2), balancing just the free bit rules out every optimum.

The [44 statements](Statement.lean) include the construction preserving the original constrained rows, examples attaining the bound, and both graph deletion criteria. The [proof guide](formal/README.md) explains how to check the statements in Lean 4.36.0. Two [finite checks](verification/README.md) reconstruct the example and test the hypotheses with indexed rows.

The local replay compiled 24 modules and checked 328 distinct declarations. The axiom audit found only `propext`, `Classical.choice` and `Quot.sound`. The checker distinguished 44 [changed statements](formal/checks/joint/Changed.lean.in) and checked 52 [expanded examples](formal/checks/joint/Literal.lean.in). Hosted verification is pending.

[Contributions and licenses](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md)
