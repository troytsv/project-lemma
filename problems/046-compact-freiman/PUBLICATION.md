# Verification record for Paper 046

## Version 1.0.0 · 31 December 2026

Troy Valiyaparampil, [Six integers and the compact Freiman model conjecture](paper/paper.pdf). [Citation](CITATION.cff) · [Contributions](CREDITS.md) · [Earlier work](PRIORITY.md) · [How to replay](formal/README.md)

The [GitHub release](https://github.com/troytsv/project-lemma/releases/tag/compact-freiman-v1.0.0) uses [commit 4d03762f14ec](https://github.com/troytsv/project-lemma/tree/4d03762f14ece01f6a11fdb713985eaebd38cfdb/problems/046-compact-freiman). The [clean build and proof audit](https://github.com/troytsv/project-lemma/actions/runs/53033400457/attempts/1) checked the extracted source archive. The [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/53033400386/attempts/1) passed on the same commit. The PDF and source ZIP matched both the checked local files and the public downloads.

## Statement and dependencies

The [contract inventory](formal/theorem-contracts.json) records the propositions tested against the compiled declarations. [Statement.lean](Statement.lean) exposes the same 32 claims. The pair test must preserve and reflect equality. The last example in Theorem 1’s discussion shows what can go wrong if one checks only preservation.

| Location | Checked declarations | Meaning |
| --- | --- | --- |
| Figure 1 and (1) | [SixData](formal/SixData.lean) · `points`, `decode`, `pair_list`, `pair_counts`, `midpoints` | The six triples of label and coordinates, the decoding rule and the pair data including doubles. |
| Theorem 1, rank | [SixModel](formal/SixModel.lean) · `unit_minor`, `plane_spans`, `hyperplane`, `rank_two` | A spanning model in dimension two and an upper bound for every spanning model in every dimension. |
| Theorem 1, cost | `SixData.width`, `SixModel.no_scalar`, `SixModel.exact_cost`, `SixModel.counterexample` | Every width-two integer coordinate is constant. Exponents two and two work. All nonnegative exponent pairs for a plane model have sum at least four, including models in a line. |
| Literal statement and example | [SixClient](formal/SixClient.lean) · `literal_rank`, `literal_cost`, `printed_budget`, `adverse`, `forward_bound_false` and the bridges they use | Compare the source list and sum-vector definition independently. The proposed replacement at cost three is an injection that loses the reverse implication. |
| Corollary 2 | [SixFamily](formal/SixFamily.lean) · `step`, `largest`, `distinct`, `attained`, `rank_upper`, `cost_lower`, `family` | For each natural $k$, including zero, the list has $6+k$ distinct entries. Rank is $2+k$ and minimum cost is four. The lower bound assumes no spanning property. |
| First extension | `SixFamily.first_apex`, `SixFamily.fails_at_32` | The first new label is 33. Using 32 with the proposed new axis violates a required equality. |

The [proof map](formal/README.md#what-the-proof-uses) explains how the formal definition by integer affine equations corresponds to full affine dimension over the reals. No enumeration of competing boxes or of all six-letter types enters the formal proof. The equivalence with real affine spanning is ordinary linear algebra. The numerical steps in Figure 1 and the obstruction are checked in Lean.

## Checks on the edition

The clean local replay used Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and [sources.json](formal/sources.json) with SHA-256 `decaac777324bafa95e2446b2bf3c4eb2f8c7635bd1a2ffe472f146b88a2c6db`. The four-module audit covered 217 declarations. The dependency replay from the 32 roots covered 215 constants, including 178 theorems. All 32 independently specified propositions matched. All 32 changes and nine direct negative applications were rejected as intended. The checks admitted only `propext`, `Classical.choice` and `Quot.sound`.

The [finite check](verification/README.md) recomputes the sum partitions independently. The rendered two-page PDF has SHA-256 `6bd9f4b0e8dfd1c2cc006a456e5ee47b0efdfa85006a920e2d0d934004b4741b`. Gemini Neon and an independent Astra reader reviewed the mathematics and both pages. The final editorial changes clarify the box convention and the source of the separate interval question. This record does not assert external peer review or settle historical priority.
