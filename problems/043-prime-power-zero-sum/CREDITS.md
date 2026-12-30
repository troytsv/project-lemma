# Contributions, sources and licenses

Troy Valiyaparampil directed the research and set the verification standards. Ava, an AI assistant, proposed the proof using a largest set of positions with nonzero coefficient at the identity and a common cancellation to compare lifts. OpenAI Codex checked that argument, shortened the ending using the coset criterion of Li, Ling, Sun and Zhu, developed the Lean proof and checking programs, ran the local mathematical checks and drafted the paper. Gemini Neon reviewed the mathematics and presentation. [How Project Lemma uses AI](../../AI_DISCLOSURE.md)

The [account of earlier work](PRIORITY.md) identifies the original question, lower example, lifting lemma, group algebra bound and zero-sum indicator. The Lean sources prove the mathematical ingredients directly. The verification programs adapt the [replay for Paper 041](https://github.com/troytsv/project-lemma/blob/free-column-balance-v1.0.0/problems/041-free-column-balance/formal/replay.py).

The code and Lean proofs use the [MIT License](../../LICENSE). The manuscript and original documentation use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [Lean toolchain](formal/lean-toolchain) and [libraries](formal/lake-manifest.json) retain their upstream licenses. The proof sources require no third-party proof files beyond these dependencies.
