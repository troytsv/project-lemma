# Verification record for Paper 023

## Version 1.0.0 · 29 December 2026

[Troy Valiyaparampil, Two-player Tower of Hanoi with compulsory moves on three pegs](paper/paper.pdf) · [Release](https://github.com/troytsv/project-lemma/releases/tag/three-peg-hanoi-v1.0.0) · [Article](https://troytsv.github.io/project-lemma/papers/023/) · [Citation](CITATION.cff)

The paper answers the three-peg normal-play question for the combined compulsory-move and consecutive-use game. Its two rules agree about the opening board. They differ over the board immediately before a change of disks. The [source comparison](PRIORITY.md) explains this choice, the correction to the three-disk example and the limits of the historical search.

An earlier private proof gave the outcome for every size under the first rule. For the second rule it gave an upper bound of six moves from five disks onward. This edition proves the outcome for every positive size under both rules and the sharp second-player deadlines for the second rule. It retains the earlier comparison and adds three exact statements. See the [proof map and replay instructions](VERIFICATION.md).

Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex assistants developed the mathematical arguments, implemented the proofs and checks, and drafted the manuscript. Earlier Codex checks examined the source readings and game examples. A separate Codex reader and Gemini Neon reviewed the mathematics and presentation of the earlier five-page version. The revision clarifies the v3 example, the strategy certificate and the treatment of terminal positions. The revised pages were checked with two PDF readers and inspected visually. No independent human peer review is claimed.

The [clean build](https://github.com/troytsv/project-lemma/actions/runs/52605026497/attempts/1) at [`855fb04ce71b`](https://github.com/troytsv/project-lemma/commit/855fb04ce71b69e59bd5791437984c03922c29b3) compiled all 27 modules with Lean 4.36.0. The kernel checked the [27 statements](Statement.lean) and audited 1,103 declarations. Only `propext`, `Classical.choice` and `Quot.sound` occur. The verifier rejected all 27 [altered statements](formal/alterations.json). In [20 other tests](checks/negative.json), Lean decided 14 propositions false and reported six type mismatches. The [tagged statement inventory](https://github.com/troytsv/project-lemma/actions/runs/52606023292/attempts/1) also passed.

The repository [licenses](../../LICENSING.md) apply to the original manuscript and documentation (CC BY 4.0) and code (MIT). The cited authors’ texts are excluded. See the [AI disclosure](../../AI_DISCLOSURE.md).
