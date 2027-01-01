# Verification record for Paper 049

## Version 1.0.0 · 1 January 2027

[Paper](paper/paper.pdf) · [Worked examples](GUIDE.md) · [Earlier work](PRIORITY.md) · [Credits](CREDITS.md) · [Reproduction instructions](formal/README.md)

The [statements](Statement.lean) require completion on the original points and inclusion of every original block. The formal link keeps the points chosen so far as a common subset of each row. Removing that subset gives the smaller sets used in the paper. Each proposed split has to give the right count on **every** set of the relevant size, including zero on the sets outside the leave.

| Paper | Selected [statement IDs](formal/theorem-contracts.json) | Check |
| --- | --- | --- |
| Theorem 1 | `short-ranks`, `added-count`, `decision`, `determined`, `packing-pairs` | Exact deficit, truncated divisibility below the threshold, retention and uniqueness, and the criterion using all qualifying graphs. |
| Theorem 2 | `packing-path`, `path`, `one-point`, `early` | Either answer is correct for every permitted chain, including the early stop. |
| Theorem 3 | `short-leave`, `uniqueness`, `early`, `restriction` | Distinct uncovered sets, without needing an old packing. |
| Lemma 4 | `one-lift` | The given split through the chosen point extends by one block avoiding it. Only the point and facet divisors are required here. |
| Lemma 5 | `terminal-point`, `terminal-size`, `terminal-forced`, `terminal` | The graph has a vertex of the required degree. Its closed neighborhood determines the proposed block. |
| Figure 1 and Section 7 | `eight-graphs`, `eight-answers`, `isolate`, `floor-at-threshold`, `point-failure`, `plane` | The two old packings and their decisions, the incorrect choice of an isolated point, the order obstructions and the missing block on thirteen points. |

A local Lean 4.36.0 build compiled 17 modules from source and audited 399 declarations. The statement checker matched 54 theorem types. For 37 general results, [Paper049.lean](formal/Paper049.lean) supplies a version on types in the lowest universe for the common checker. A second comparison checks the originals at arbitrary universes. The checks distinguish 54 altered types and their general forms where applicable. Separate files require 38 specified type errors. A type error by itself says nothing about the truth of the competing proposition. The axiom audit permits only `propext`, `Classical.choice` and `Quot.sound`.

[Independent finite checks](verification/README.md) reconstruct both eleven-block packings and the two 334-block packings. The construction on 64 points and the two-step example in Section 6 are worked calculations outside the formal claims, as are the historical comparisons.

Gemini Neon and a separate Astra reader reviewed the mathematics and rendered pages. This is an AI-assisted preprint without recorded human peer review. The [workflow](../../.github/workflows/steiner-completion.yml) checks the edition, rebuilds the manuscript and replays the proof from the release archive.

The [clean build and theorem checks](https://github.com/troytsv/project-lemma/actions/runs/53081494162/attempts/1) and [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/53081494220/attempts/1) passed on the [released revision](https://github.com/troytsv/project-lemma/commit/4f0835a96468a87443dee0a2c76bf875cc2930cc). The [release](https://github.com/troytsv/project-lemma/releases/tag/steiner-completion-v1.0.0) includes the seven-page PDF, sources and checksums. The PDF has SHA-256 `eb56949c7de6013271f329ff298171301af1c8be4af1dece2b303fa441f9a3c8`.
