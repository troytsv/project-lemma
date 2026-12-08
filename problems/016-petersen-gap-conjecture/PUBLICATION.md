# Publication record

## Version 1.0.0 · 1 December 2026

*The Gap-Vertex Number of Generalized Petersen Graphs*, by Troy Valiyaparampil, proves the formerly open three-label branch of Sundarrajan and Murugan’s Conjecture 4.1. It gives the complete piecewise classification with explicit credit for the known branches. The release includes the manuscript, Lean proof, eleven theorem contracts, and a separate program for checking the certificates. [Manuscript](paper/paper.pdf) · [Prior work](solution/PRIORITY.md) · [Verification](formal/VERIFICATION.md)

## Verified public release

All three [hosted verification jobs](https://github.com/troytsv/project-lemma/actions/runs/46711958065) passed at the tagged commit [`d0899abe7604`](https://github.com/troytsv/project-lemma/commit/d0899abe7604f90402745f7119a09798f0a75493). An independent program checked all 1,324 bounded parameter pairs and all 53 explicit words on the physical graphs. A fresh build of the extracted source archive reproduced the manuscript PDF byte for byte and passed all eleven theorem contracts and axiom audits across sixteen Lean modules.

An anonymous download verified the PDF, source ZIP and checksum manifest against the tag. Every source ZIP entry matched the tagged Git tree. [Published release](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.0) · [Tagged source](https://github.com/troytsv/project-lemma/tree/petersen-gap-conjecture-v1.0.0/problems/016-petersen-gap-conjecture)

| Asset | SHA-256 |
| --- | --- |
| petersen-gap-conjecture-v1.0.0.pdf | `9f36105e5d53f655d1764b7e6cdf59ecb89d4b9b9e6632eb5f0bbc116ebf58b9` |
| petersen-gap-conjecture-v1.0.0-sources.zip | `ebd630356053ec307eed9101a2bbc63ce161e5a88cd78ad6e7a6c2ea614b37d8` |
| SHA256SUMS.txt | `01382d9b0c50325ddf090af160dc5621b15b194f5d1e82ccb42338f30458ed13` |

## Palomar registration · 8 December 2026

Palomar registered the complete gap-vertex classification as [PALOMAR-2026-12-08-000054, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000054&version=1). Its mechanical verification checked the dedicated [Lean proof snapshot](https://github.com/troytsv/project-lemma/tree/25cfa7c4785691e76996e036b2b77ab379ba8f2a/problems/016-petersen-gap-conjecture/palomar). The automated editorial review reported no blocking issues, warnings or requested changes. Independent human peer review remains outstanding. [Registry verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/47988861304)
