# Verification record for Paper 041

## Version 1.0.0 · 29 December 2026

Troy Valiyaparampil, [The cost of balancing free columns in constrained pairwise testing](paper/paper.pdf). [Citation](CITATION.cff) · [Release](https://github.com/troytsv/project-lemma/releases/tag/free-column-balance-v1.0.0) · [Earlier work](PRIORITY.md)

For every minimum suite size $N\ge 6$, the greatest possible cost of balancing all free binary columns in pairwise testing is $\lfloor(N-1)/3\rfloor$ additional rows. Requiring a common first one fits within the same budget. On the [six-test instance](paper/paper.pdf#page=2), balancing just the free bit rules out every optimum.

The [44 statements](Statement.lean) include the construction preserving the original constrained rows, examples attaining the bound, and both graph deletion criteria. The [proof guide](formal/README.md) explains how to check the statements in Lean 4.36.0. Two [finite checks](verification/README.md) reconstruct the example and test the hypotheses with indexed rows.

The [clean build](https://github.com/troytsv/project-lemma/actions/runs/52559987983/attempts/1) at [`75b4972aa387`](https://github.com/troytsv/project-lemma/commit/75b4972aa387a35bc00a2bac10d8dbfeba9a27b6) compiled 24 modules and checked 328 distinct declarations. The axiom audit found only `propext`, `Classical.choice` and `Quot.sound`. The checker distinguished 44 [changed statements](formal/checks/joint/Changed.lean.in) and checked 52 [expanded examples](formal/checks/joint/Literal.lean.in). The [tagged statement inventory](https://github.com/troytsv/project-lemma/actions/runs/52561477190/attempts/1) also passed.

Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex developed the proofs, formalized them in Lean, ran the checks and drafted the paper. Gemini Neon and a separate Astra reader reviewed the mathematics and presentation before the final edits. [Contributions and licenses](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md)
