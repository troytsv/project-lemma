# Contributions and licenses

Troy Valiyaparampil directed the research and set the verification standards. Ava, an AI assistant, supplied the degree-reflection argument and the bound below one third. OpenAI Codex developed the proof for indexed inputs, checked the comparisons, wrote the Lean proofs and verification programs, ran the checks and drafted the paper. Gemini Neon reviewed the mathematics and presentation. The [verification record](PUBLICATION.md) describes the checks and their limits. [How Project Lemma uses AI](../../AI_DISCLOSURE.md)

[Paper 042](https://github.com/troytsv/project-lemma/releases/tag/affine-cover-inequalities-v1.0.0) supplies the affine set-cover estimate and the compression and selection arguments. Its 79 Lean files through [LineProof](formal/LineProof.lean) are included here so the dependency can be rebuilt with the new proof. [Earlier work](PRIORITY.md) gives the mathematical comparisons.

## Included proof sources

The following files retain their original licenses. [Source revisions and hashes](formal/licenses/upstream.json) identify the original files. [The replay inventory](formal/sources.json) identifies the files as distributed.

* Google DeepMind, [`formal-papers` at `73c76b4b`](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86). [CriticalCover](formal/PaperLib/Combinatorics/SetFamily/CriticalCover.lean) supplies the finite-family covering number and the underlying definitions. This file is unchanged. [Apache License 2.0](formal/licenses/dm/LICENSE)
* [`yachi/lean-playground` at `cdf4d695`](https://github.com/yachi/lean-playground/tree/cdf4d695d275ee43c26c993ce57123287aa53fd8/LeanPlayground/CoverFree) supplies a formal proof of Stehlík's theorem in the dual formulation. [Weighted](formal/LeanPlayground/CoverFree/Weighted.lean) is unchanged. The adaptations in [Basic](formal/LeanPlayground/CoverFree/Basic.lean), [Partition](formal/LeanPlayground/CoverFree/Partition.lean) and [Stehlik](formal/LeanPlayground/CoverFree/Stehlik.lean) remove deprecated `sup_eq_union` proof hints for Lean and Mathlib 4.36.0. Each changed file is marked. [Apache License 2.0](formal/licenses/yd/LICENSE)

Project Lemma's own proof and checking code is under the [MIT License](../../LICENSE). The verifier adapts the [Paper 042 replay](https://github.com/troytsv/project-lemma/blob/affine-cover-inequalities-v1.0.0/problems/042-affine-cover-inequalities/formal/replay.py). The manuscript and original documentation use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Lean](formal/lean-toolchain) and the [pinned packages](formal/lake-manifest.json) are external dependencies with their own licenses. The archive contains source files only for the formal development.
