# Verification record for Problem 028

## Version 1.0.0 · 21 December 2026

**Troy Valiyaparampil.** [Reflections and Erasures for Seven Progression-Free Integers](paper/paper.pdf). Project Lemma 028, preprint. [Citation](CITATION.cff) · [Reader guide](README.md) · [Proof, checks and claim map](formal/README.md)

This is the candidate record. The version and date identify the manuscript. The [planned tag](https://github.com/troytsv/project-lemma/tree/seven-point-reflections-v1.0.0/problems/028-seven-point-reflections) and [release address](https://github.com/troytsv/project-lemma/releases/tag/seven-point-reflections-v1.0.0) identify the intended edition. Verification of a public release requires separate receipts.

| Question | Evidence at preparation |
| --- | --- |
| What is counted? | All ordered pairs of the same seven distinct integers, with equal arguments allowed. Erasure acts on both factors. Theorems 1–3 require no nonconstant three-term arithmetic progression. The survival inequality (1) holds even with progressions. |
| What is sharp? | The minimum of 33 is attained by exactly two families under translation and nonzero integer dilation. Exactly one family prevents the loss of seven. Theorem 2 gives 27 and 20 for a single sequence of choices. Theorem 3 gives the exact one-step bound for every nonnegative initial limit. |
| How was the mathematics checked? | Two exact enumerations agree on all 138 normalized shapes with score at most 36 and excess at least two. The score-38 calculation separately excludes a best remaining count of 31 or more. Checks include signed changes of scale, a missing case, an altered erasure and the failure of the endpoint strategy at 35. |
| What does Lean check? | [The statement sheet](Statement.lean) and [the inventory](formal/theorem-contracts.json) give 31 propositions on integer sets. The proof includes the six-point input. A release requires a clean archive replay, the source and transitive axiom audits and the changed-type controls. The Python counts of intermediate configurations are separate evidence. |
| Who checked it? | OpenAI Codex performed the mathematical and rendered-page self-review, including the figure, tables and two PDF extractions. Both enumeration programs came from the same research session. No independent human peer review is recorded. See [Contributions, p. 8](paper/paper.pdf#page=8) and [AI disclosure](../../AI_DISCLOSURE.md). |
| What is the priority claim? | The sets themselves occur in prior work. [The source comparison](PRIORITY.md) records the historical examples and the narrower prior theorems. Priority of the seven-point conclusions remains open to correction. |

The candidate PDF has SHA-256 `dd61cedb78e717b877b7ff7fb26c1dbcbcbe26972326b9d4c314fa6c17819b52`. The [verification workflow](../../.github/workflows/seven-point-reflections.yml) targets one commit and rebuilds the Lean proof from its checked source ZIP. [The archive comparison](checks/audit_exact_archive.py) binds the revision, source files, manuscript, module coverage and theorem reports. Hosted verification and public download checks remain pending at this revision.

No journal submission, external registry entry or DOI is claimed. [License and attribution terms](../../LICENSING.md) apply.
