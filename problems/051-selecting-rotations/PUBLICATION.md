# Verification record for Paper 051

## Version 1.0.0 · 1 January 2027

[Paper](paper/paper.pdf) · [Earlier work](PRIORITY.md) · [Contributions](CREDITS.md) · [Reproduction instructions](formal/README.md)

The [statements](Statement.lean) test the original binary words. A subspace and a set of shift positions are chosen before the erasures and the word. A surviving shift must work for every coordinate of that word. Repeated images are allowed in the unrestricted budget. The full-orbit version distinguishes every pair among all positions, including unselected ones.

| Paper | Selected [contract IDs](formal/theorem-contracts.json) | What is checked |
| --- | --- | --- |
| Theorem 1 and Section 2 | `hits`, `per-phase`, `total`, `budget` | Counting positions agrees with surviving erasures. The quota in each residue gives a sharp total under the size cap. |
| Theorem 1, simultaneous attainment | `full-budget`, `simultaneous`, `rotations` | A single space works for all feasible loss levels with distinct images. The codimension bound from 048 is replayed here. |
| Theorem 2 and Lemma 3 | `physical`, `class-distinct`, `minimum-hits`, `all-sets` | Interleaving preserves codimension. A word with prescribed successful starts makes the complete-class count exact. |
| Lemma 4 and construction | `parity-iff`, `triple-essential`, `triple-rank`, `tower` | Both jump restrictions are necessary. The successful kernel gives rank three and a unique-hit witness. The short spaces give the stated family. |

A clean local Lean 4.36.0 replay rebuilt 19 proof modules and audited 402 declarations. It matched 53 statements, including twelve from 048, distinguished 53 individual type changes and rejected 16 direct misapplications. The axiom check permits only `propext`, `Classical.choice` and `Quot.sound`. A rejected type by itself does not disprove the altered assertion. [The proof map](formal/README.md) explains the independent clients, import checks and proof dependencies.

[The example script](verification/README.md) separately checks every word at lengths 3, 6, 9 and 12. At larger lengths it checks particular witnesses and failures. The historical comparisons and additional constructions in Section 5 are by hand.

Gemini Neon and a separate Astra reader reviewed the mathematics and all five rendered pages. The final editorial changes were checked against their reports. This AI-assisted preprint has no recorded human peer review. The [workflow](../../.github/workflows/selecting-rotations.yml) checks the edition, rebuilds the paper and replays the proof from the release archive.

The [clean build and theorem checks](https://github.com/troytsv/project-lemma/actions/runs/53116495614/attempts/1) and [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/53116495525/attempts/1) passed on the [released revision](https://github.com/troytsv/project-lemma/commit/b06f3e5f0c1a6949a79323fa96aaa8f7e264d293). The [release](https://github.com/troytsv/project-lemma/releases/tag/selecting-rotations-v1.0.0) includes the five-page PDF, sources and checksums. The PDF has SHA-256 `aa87a3e8de027854fe88f873b97758ed8d53ade63bf69fd1435e1e95687ab04b`.
