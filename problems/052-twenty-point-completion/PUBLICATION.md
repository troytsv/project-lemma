# Verification record for Paper 052

## Version 1.0.0 · 1 January 2027

[Paper](paper/paper.pdf) · [Earlier work](PRIORITY.md) · [Contributions](CREDITS.md) · [Reproduction instructions](formal/README.md)

The [formal statements](Statement.lean) use twenty labelled points numbered from zero. Point $p$ in the paper has index $p-1$ in Lean. A packing is a finite set of six-element subsets. The test on distinct blocks is that their intersection has size at most two.

| Question | Selected [contract IDs](formal/theorem-contracts.json) | Scope |
| --- | --- | --- |
| How large can a packing be? | `bound`, `even`, `plain-opt`, `mixed-opt` | The upper bound of 40, the intersections in a maximum packing and examples attaining the bound. |
| What happens at 39? | `range`, `low-card`, `full-card`, `recover`, `one-row`, `one-family` | The degree counts and the recovered block for every input, including uniqueness of the extension on those points. |
| Can a packing stop at 38? | `maximal`, `blocked-packing`, `blocked-last` | A specific packing that rules out every possible addition. The [model check](formal/audit/Model.lean.in) also includes an extendible example. |
| How close can two optima be? | `common-limit`, `common-pair`, `no-renaming`, `inequivalent` | A common-block bound for arbitrary distinct optima. The two displayed packings share 36 blocks and are inequivalent under all permutations of the points. |

A clean local Lean 4.36.0 replay built 14 proof modules and audited 292 declarations. All 48 expected theorem types matched. The checker distinguished 48 individual changes to those types. Lean also rejected three direct misapplications, two exchanging 38 and 39 and one reversing the relabelling verdict. A rejection by itself does not refute the changed assertion. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The proof audit checks the local declarations and relies on the specified Lean and library environment.

The [example program](verification/README.md) independently reconstructs the two packings from Table 1, checks both choices at 38 and identifies the missing block at 39. It also exhibits collisions from incomplete switches. The historical comparisons with codes and trades are by hand.

Gemini Neon and a separate Astra reader reviewed both proofs and all five rendered pages. The editorial corrections were checked against the reports. This AI-assisted preprint has no recorded human peer review. The [workflow](../../.github/workflows/twenty-point-completion.yml) checks the examples and edition, compiles the manuscript and replays the proof from the release archive.

The [clean build and theorem checks](https://github.com/troytsv/project-lemma/actions/runs/53171854194/attempts/1) and [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/53171855247/attempts/1) passed on the [released revision](https://github.com/troytsv/project-lemma/commit/50674be6b8d1382f30120b5699b199d876ea33fd). The [release](https://github.com/troytsv/project-lemma/releases/tag/twenty-point-completion-v1.0.0) includes the five-page PDF, sources and checksums. The PDF has SHA-256 `17497ecc7c4e9a1fc95d4512fddc2114c1c4344b90165a2e49bb7a5cfe850643`.
