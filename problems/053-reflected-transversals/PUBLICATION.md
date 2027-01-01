# Verification record for Paper 053

## Version 1.0.0 · 1 January 2027

[Paper](paper/paper.pdf) · [Earlier results](PRIORITY.md) · [Contributions](CREDITS.md) · [Reproduction instructions](formal/README.md)

The [formal statements](Statement.lean) ask for an actual hitting set or total dominating set with the stated size bound. Every count uses the given finite vertex set. Equal hyperedges can have distinct labels. For total domination, a chosen vertex must itself have a chosen neighbor.

| Question | Selected [statement IDs](formal/theorem-contracts.json) | What was checked |
| --- | --- | --- |
| How many vertices suffice? | `six`, `total-six`, `transversal`, `total-bound` | Theorem 1 and Corollary 2 at six, and the bounds from Theorem 3 for every minimum edge size from five onward. |
| What makes the improvement possible? | `weigh`, `incidence`, `residual`, `capped`, `indexed` | Reflection, disjoint choices and the residual cover estimate. The archive includes the proof of the earlier affine inequality from [Paper 042](https://troytsv.github.io/project-lemma/papers/042/). |
| When is the comparison strict? | `improve`, `best`, `balanced`, `crosses` | Comparison with the uniform-weight application of the earlier inequalities. At equal positive counts of vertices and edges the gain is strict. |
| How do the examples test the bounds? | `fifteen`, `threshold`, `cover60` | The 15-vertex graph needs four choices, the complete graph on six vertices shows why degree five is insufficient, and 60 blocks of size 54 cannot cover every 19-subset of 60 points. |

The [proof guide](formal/README.md) maps all 29 statements to the paper and sources. A clean local Lean 4.36.0 build compiled 88 modules and audited 803 declarations. It matched all 29 expected types and distinguished 29 altered types. Lean also rejected direct uses with a smaller coefficient, a weaker degree hypothesis and a larger covering bound. These tests check what the cited proofs establish. Rejection alone does not disprove an altered claim. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The checks rely on the specified Lean and library environment.

The [example program](verification/README.md) checks all 3,375 ordered triples on the circle, the bounds on both graphs, repeated incidence columns and the arithmetic for the covering example. The historical comparisons are by hand. The conjectured graph coefficient $4/13$ remains outside the result.

Gemini Neon and a separate Astra reader reviewed the argument, evidence and all five rendered pages. The corrected edition was checked against both reports. This AI-assisted preprint has no recorded human peer review. The [verification workflow](../../.github/workflows/reflected-transversals.yml) checks the examples, compiles the manuscript and rebuilds the proof from the source archive.

The [clean build and theorem checks](https://github.com/troytsv/project-lemma/actions/runs/53203873593/attempts/1) and [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/53203873443/attempts/1) passed on the [released revision](https://github.com/troytsv/project-lemma/commit/61c3af0e68d3ac6f5cec93f94d1a3001df88af2c). The [release](https://github.com/troytsv/project-lemma/releases/tag/reflected-transversals-v1.0.0) includes the five-page PDF, sources and checksums. The PDF has SHA-256 `a2045ed333949756bbe1a43551c837f0345d10aff8020df1a314fe0085459d48`.
