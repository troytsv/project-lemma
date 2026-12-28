# Verification record for Paper 039

## Version 1.0.0 · 28 December 2026

Troy Valiyaparampil, [A Sharp Height Threshold for Cubic Imbalance in Latin Rectangles](paper/paper.pdf). [Release](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-cutoff-v1.0.0) · [Citation](CITATION.cff) · [Earlier work](PRIORITY.md)

[Paper 036](https://troytsv.github.io/project-lemma/papers/036/) gives cubic bounds below $6/\pi^2$. Theorem 1 proves the converse. At the threshold and at every larger fixed proportion below one, Theorem 2 gives sequences of widths on which the minimum imbalance divided by the cube of the width tends to zero. Rounding the height up and rounding it down can require different widths. The power saving applies strictly above the threshold.

[Statement.lean](Statement.lean) lists the 29 principal statements. The [proof guide](formal/README.md) explains how to reproduce the checks. The [examples](verification/physical.py) and historical comparison are separate from the formal theorems.

The [clean build](https://github.com/troytsv/project-lemma/actions/runs/52215888908/attempts/1) at [`5607536c0b19`](https://github.com/troytsv/project-lemma/commit/5607536c0b193f2d217b443610512358ec959c98) compiled 414 modules with Lean 4.36.0. The axiom audit covered 4,405 declaration entries under 4,380 distinct names. Only `propext`, `Classical.choice` and `Quot.sound` occur. All 83 [changes to principal statements](formal/alteration-modes.json) were distinguished. The [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/52215888723) also passed.

Troy Valiyaparampil directed the research. OpenAI Codex developed the proofs, formalized them in Lean, ran the checks and drafted the paper. Gemini Neon and a separate GPT-6.3 Astra reader reviewed the mathematics and presentation of an earlier version. No human mathematical review or journal peer review is recorded. [AI disclosure](../../AI_DISCLOSURE.md)
