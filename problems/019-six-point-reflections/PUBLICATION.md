# Publication record for Problem 019

## Version 2.0.0 · candidate of 12 December 2026

This edition extends the integer classification to all prime fields and proves the uniform deletion theorem. See the [proof inventory](formal/theorem-contracts.json), [reader guide](GUIDE.md), [scope and attribution](solution/PRIORITY.md) and [reproduction instructions](formal/VERIFICATION.md). The two collision arguments have distinct module paths so neither can shadow the other. Sharpness of the deletion bounds concerns a single guarantee across all prime fields. Human peer review remains pending. Publication and hosted verification are separate steps.

## Version 1.0.1 · 11 December 2026

Restoring the sixth point in the first equality case shows where seven new reflections arise. A second crossing illustrates how the progression condition filters candidates.

All 3 [hosted checks](https://github.com/troytsv/project-lemma/actions/runs/48891973938) passed at [the tagged commit ffc147f07a73](https://github.com/troytsv/project-lemma/commit/ffc147f07a73a940a2df61538fb2f9bd82f35f37). The public PDF and source archive matched the manifest and tagged source. [Release](https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v1.0.1) · [PDF](https://github.com/troytsv/project-lemma/releases/download/six-point-reflections-v1.0.1/six-point-reflections-v1.0.1.pdf) · [Verification record](publication-actions/v1.0.1.github.release/outcome.json)

## Version 1.0.0

The paper determines the minimum of the reflection image of six progression-free integers. The minimum is 26, with four affine classes of equality cases. The research, independent calculations and bibliography review took place on 11 December 2026. Independent human peer review is pending.

The manuscript, exact classifiers and proof sources are distributed with the problem. The three independent calculations agree on the equality representatives. The [scope audit](solution/INDEPENDENT.md) documents the fractional boundary control and distinguishes the unbounded search from its diameter-limited checks. The [verification guide](formal/VERIFICATION.md) identifies the physical contracts and the role of each proof module.

## Verified version 1.0.0 release

The three [hosted verification jobs](https://github.com/troytsv/project-lemma/actions/runs/48885870645) passed at the tagged commit [ebcc2008139d](https://github.com/troytsv/project-lemma/commit/ebcc2008139d6909b587eef0a2fbdd37fb173bea). The clean Lean build checked 32 proof modules, all 14 theorem contracts and their axiom dependencies. Each of eight deliberately altered contracts failed its expected type check. The workflow includes a downloadable audit of the declarations in every compiled proof module.

The [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/48885975450) also passed. An independent build from the source ZIP reproduced the manuscript PDF and bibliography byte for byte, reran all three exact computations, and replayed the Lean verification. An anonymous download matched each archived source file to the tagged Git tree and verified the three asset digests. [Release](https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v1.0.0) · [Tagged sources](https://github.com/troytsv/project-lemma/tree/six-point-reflections-v1.0.0/problems/019-six-point-reflections)

| Asset | SHA-256 |
| --- | --- |
| six-point-reflections-v1.0.0.pdf | `253a302eec5b85685a5727a4c9af3a3cacb572b7d35fc7798b242fdc3c765e57` |
| six-point-reflections-v1.0.0-sources.zip | `2526a7ee8a12698bdc8dd6cf4d7797042672d85886fc9dd135bfe0b184161edf` |
| SHA256SUMS.txt | `d460ec9f500242448bf887cb2c93bf4ef7fc50d877253bc250dfc294c4726cae` |
