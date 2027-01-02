# Contributions and licenses

Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex developed the covering construction, the finite example and the lower bounds, wrote the Lean proofs and verification programs, ran the checks and drafted the paper. During review Gemini Neon suggested retaining the dependence on the group count in the lower bound for shared repairs. Codex checked the stronger inequality and incorporated it into the proofs.

[Adam Morello](https://hexagonmath.org/pdf/2612.09545v1#page=10) posed the question about the excess and supplied the leading term and earlier bounds. The [prior work note](PRIORITY.md) describes the comparisons and identifies the sources for the recursion, the partial spread, the geometric repair method and the small transversal examples. The finite proofs here use no imported Project Lemma proof objects. The build and audit programs adapt the [Paper 051 verification tools](https://github.com/troytsv/project-lemma/blob/selecting-rotations-v1.0.0/problems/051-selecting-rotations/formal/README.md).

Project Lemma's proof and checking code is under the [MIT License](../../LICENSE). The manuscript and original documentation use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Lean](formal/lean-toolchain) and the [pinned libraries](formal/lake-manifest.json) are external dependencies with their own licenses.

[Verification record](PUBLICATION.md) · [How Project Lemma uses AI](../../AI_DISCLOSURE.md)
