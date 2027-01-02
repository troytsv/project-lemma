# Verification record for Paper 054

## Version 1.0.0 · 2 January 2027

[Paper](paper/paper.pdf) · [Worked example](GUIDE.md) · [Prior work](PRIORITY.md) · [Contributions](CREDITS.md) · [Replay instructions](README.md#replay-the-finite-proofs)

A cover counts distinct blocks. In a repair calculation, a single block used for several repairs can be charged several times. Theorem 2 gives a lower bound on the actual number of blocks under its edit limit.

| Question | Selected [statement IDs](formal/theorem-contracts.json) | What was checked |
| --- | --- | --- |
| What does the construction save? | `baseline`, `dyadic`, `group-choice`, `transfer` | Theorem 1 gives the half-size lower bound and an upper bound with cubic excess. The field slopes keep each exceptional hyperplane from leaving more than one group unsplit. |
| How much do separate repairs cost? | `moment`, `local-price`, `separate`, `example-charge` | Section 3 bounds the sum of the charges for individual rows. At strength 13 that sum includes at least 377 extra blocks. |
| What if several rows share a block? | `capture`, `hull`, `packing`, `prefix`, `heavy`, `actual`, `edits` | The proof of Theorem 2 selects targets inside a row and counts disjoint families of blocks. The inequality includes the factor $2^t/(2k)-1$. |
| Can both bounds use the same edit limit? | `realize`, `near-upper`, `near-lower` | Yes, when $r=\lfloor t/64\rfloor\ge\max(2g,g+40)$ in the paper's parameters. |
| What happens on 4,096 points? | `example-lower`, `example-plan`, `example-upper` | The construction gives 18,174 blocks. Four links in the recursion give a lower bound of 16,402. |

The [proof map](formal/README.md) covers all 46 statements. Two clean local builds with Lean and Mathlib 4.36.0 each compiled 12 modules and audited 394 declarations. Each build matched the 46 expected types, distinguished 46 altered types and checked 59 paths through proof bodies. The two negative clients produced the 16 required rejections. A rejected application establishes a mismatch with the cited proof. It leaves the truth of the alternative statement open. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The separate [example program](verification/README.md) constructs the 18,174 blocks and checks local hitting numbers and numerical comparisons. The formal proofs of both bounds on the example are independent of the program. The asymptotic consequences and literature comparisons are explained in the paper. The exact example minimum and the optimal order of the unrestricted excess remain open here.

Gemini 4 Neon (High) and an independent GPT-6.3 Astra reader reviewed the proofs and the presentation on all seven pages. The final reading used PDF `1c58485f4d985d9261dcafe031d477f939875684a02e463a069ed56e84562dd8`. After minor clarifications on pages 2–6, we checked the edits, all page turns and the final rendering, PDF `8582a4a4d8f2fca1f3c8d5e28b17880a21dc0b4c489748a424868fdb44f5dfa8`. The finite claims and proof sources are unchanged from that reading. This AI-assisted preprint has no recorded human peer review. The [verification workflow](../../.github/workflows/half-size-coverings.yml) checks the example, builds the paper and replays the formal proofs from the release source archive.

The [clean build and theorem checks](https://github.com/troytsv/project-lemma/actions/runs/53268115330/attempts/1) and [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/53268115049/attempts/1) passed on the [released revision](https://github.com/troytsv/project-lemma/commit/79250c84bd42e9d3bb1a24274a6271629b1adfba). The [release](https://github.com/troytsv/project-lemma/releases/tag/half-size-coverings-v1.0.0) includes the seven-page PDF, sources and checksums. The PDF has SHA-256 `8582a4a4d8f2fca1f3c8d5e28b17880a21dc0b4c489748a424868fdb44f5dfa8`.
