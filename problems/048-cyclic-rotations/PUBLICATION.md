# Verification record for Paper 048

## Version 1.0.0 · 1 January 2027

[Paper](paper/paper.pdf) · [Earlier work](PRIORITY.md) · [Credits](CREDITS.md) · [Reproduction instructions](formal/README.md)

The [statement sheet](Statement.lean) uses binary subspaces on the original cyclic coordinates. The shift is chosen after the word and before any coordinate. In `claim_rotations` the upper bound says that dimension plus the claimed maximum is at least the word length. The construction gives equality.

| Paper | [Contract IDs](formal/theorem-contracts.json) | What is checked |
| --- | --- | --- |
| Section 1, Theorem 1 | `rotations`, `original`, `rotation-iff` | The finite union and shifted-word formulations agree. Both bounds hold for every nonnegative exponent. |
| Section 2, last index | `period`, `difference`, `height` | The shift has the stated period, its three-step difference is nilpotent and every nonzero check has a last nonzero level. |
| Section 2, Lemma 3 | `phase-period`, `phase`, `same-phase`, `collision` | A final triple has a unique zero. The last index determines its position and conversely. |
| Section 2, conclusion | `upper` | Evaluation on the realized pairs bounds the dimension of the annihilator. |
| Section 3 | `witness` | A subspace of the required dimension covers by shifts. Separate comparisons check the construction, including the choice of a simultaneous shift and surjectivity. |

The local Lean 4.36.0 replay rebuilt seven proof modules, audited 134 declarations, checked twelve statement matches and four additional construction types, distinguished twelve altered types and rejected five direct misapplications. The declarations used only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. A type mismatch alone does not disprove an altered statement.

The [word checks](verification/README.md) independently cover every word at lengths three, six and twelve, with separate tests of the offsets. The 51 examples at length 48 are samples. The general proof does not depend on their coverage. The introduction, comparisons and historical discussion are outside the formal verification.

Gemini Neon and a separate Astra reader reviewed the proof and rendered manuscript. This is an AI-assisted preprint without recorded human peer review. The [workflow](../../.github/workflows/cyclic-rotations.yml) checks the edition, rebuilds the manuscript and replays the Lean proof from the release archive.

The [clean build and theorem checks](https://github.com/troytsv/project-lemma/actions/runs/53061807813/attempts/1) and [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/53061807804/attempts/1) passed on the [released revision](https://github.com/troytsv/project-lemma/commit/9d8481230629051e600859f9ef2f44f4eda54a23). The [release](https://github.com/troytsv/project-lemma/releases/tag/cyclic-rotations-v1.0.0) includes the four-page PDF, sources and checksums. The PDF has SHA-256 `192396d5fe113f5ab199a09b9ec3d72e2c4be8635eb0c785d0b3d04bbee00b7c`.
