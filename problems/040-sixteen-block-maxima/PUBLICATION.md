# Verification record for Paper 040

## Version 1.0.0 · 28 December 2026

Troy Valiyaparampil, [The Maximum Order of a Pair Covering with Sixteen Blocks](paper/paper.pdf). [Release](https://github.com/troytsv/project-lemma/releases/tag/sixteen-block-maxima-v1.0.0) · [Citation](CITATION.cff) · [Earlier work](PRIORITY.md)

Theorem 1 determines the maximum order for every capacity $k\ge3$. It also gives the criterion for $C(v,k,2)\le16$ when $v\ge k$. For example, sixteen blocks of size 24 suffice for 81 points and cannot cover 82. The minimum at 82 follows by combining the exclusion with an archived seventeen-block covering. The comparison with [fifteen blocks](https://troytsv.github.io/project-lemma/papers/031/) and the historical attributions are separate from the Lean proof.

[Statement.lean](Statement.lean) gives the 28 principal statements. The [proof guide](formal/README.md) locates the constructions, finite certificates and replay. The [examples](verification/README.md) include the 44-point design and the obstruction to extending it by the usual 93 points.

The [clean build](https://github.com/troytsv/project-lemma/actions/runs/52382905964/attempts/1) at [`4ba2152461fc`](https://github.com/troytsv/project-lemma/commit/4ba2152461fccc2a5093fe01c7183584aacf3565) compiled 531 modules with Lean 4.36.0. The axiom audit checked 20,992 declaration entries under 20,976 distinct names. Only `propext`, `Classical.choice` and `Quot.sound` occur. The replay distinguished all 84 [changed statements](formal/alterations.json) and checked 51 [boundary examples](formal/checks/joint/Literal.lean.in). The [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/52382905726) also passed.

Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex developed the proofs, formalized them in Lean, ran the checks and drafted the paper. Gemini Neon and a separate Astra reader reviewed the mathematics and presentation before the final corrections. [AI disclosure](../../AI_DISCLOSURE.md)
