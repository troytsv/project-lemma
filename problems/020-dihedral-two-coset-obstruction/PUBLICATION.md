# Problem 020 publication record

## Version 2.0.4 · 19 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.4/dihedral-two-coset-obstruction-v2.0.4.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.4/dihedral-two-coset-obstruction-v2.0.4-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/dihedral-two-coset-obstruction-v2.0.3)

The double-fibre diagram shows six differences. The paper labels the order-50 witnesses and works through one profile before explaining the batched calculation. The results and Lean proofs are unchanged from v2.0.3.

## Version 2.0.3 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.3/dihedral-two-coset-obstruction-v2.0.3.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.3/dihedral-two-coset-obstruction-v2.0.3-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/dihedral-two-coset-obstruction-v2.0.2)

This edition standardizes theorem and proof typography, verification notes and references. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 7 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/e86b4f303f268bfc8fb2e3c4f94eb97b6c928f35/problems/020-dihedral-two-coset-obstruction/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/48895778958/attempts/1).

## Previous publication record

## Version 2.0.2 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.2/dihedral-two-coset-obstruction-v2.0.2.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.2/dihedral-two-coset-obstruction-v2.0.2-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/dihedral-two-coset-obstruction-v2.0.1)

This edition shortens the closing credit and links the paper to its release. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 7 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/e86b4f303f268bfc8fb2e3c4f94eb97b6c928f35/problems/020-dihedral-two-coset-obstruction/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/48895778958/attempts/1).

## Previous publication record

## Version 2.0.1 · 12 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.1/dihedral-two-coset-obstruction-v2.0.1.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.1/dihedral-two-coset-obstruction-v2.0.1-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/dihedral-two-coset-obstruction-v2.0.0)

This edition revises the exposition and typography. The mathematical claims are unchanged. The proof inputs match [revision e86b4f30](https://github.com/troytsv/project-lemma/tree/e86b4f303f268bfc8fb2e3c4f94eb97b6c928f35/problems/020-dihedral-two-coset-obstruction/formal) from the [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/48895778958/attempts/1). The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare sources and statements and rebuild the manuscript. They reuse the earlier Lean results.

## Earlier record

## Version 2.0.0

*Two-Coset and One-Overlap Obstructions for Dihedral Difference Bases*, by Troy Valiyaparampil. At the lower bound of \(2p+1\) selected motions, the new results exclude exactly one repeated mixed representation for \(p=7,13,31\). The corresponding splits are \(5+10\), \(10+17\), and \(26+37\), in either orientation. Both orientations of \(2+5\) occur at three. Sakuma and Shinohara's earlier classification implies the exclusion at seven. The proofs at thirteen and thirty-one cover arbitrary exponent sets of the stated sizes. The unrestricted minima at thirteen and thirty-one remain open here. [Manuscript](paper/paper.pdf) · [Exact statements](Statement.lean) · [Verification](formal/VERIFICATION.md) · [Priority review](solution/PRIORITY.md)

## Version 1.0.0

*Two-Coset Components in Dihedral Difference Bases*, by Troy Valiyaparampil. Version 1.0.0 gives the two-coset obstruction for every prime at least seven, together with witnesses in both orientations at five. Existence at the unrestricted lower bound for primes eleven and thirteen remains open here. [Manuscript](paper/paper.pdf) · [Citable metadata](CITATION.cff)

The Lean contracts refer directly to size, quotients and exponent classes in the dihedral group. The paper describes AI contributions to the investigation and formalization. Independent human peer review is pending. [Exact statements](Statement.lean) · [Verification instructions](formal/VERIFICATION.md) · [Priority review](solution/PRIORITY.md)

### Verified public release

All three [hosted verification jobs](https://github.com/troytsv/project-lemma/actions/runs/48881336175) passed at the tagged commit [`786e824b8147`](https://github.com/troytsv/project-lemma/commit/786e824b814710d905eff402fd6e34b39b2479a5). Independent permutation checks covered all 50 elements for each order-50 witness and all 98 for the order-98 control. A fresh build of the extracted source archive reproduced the manuscript PDF byte for byte and passed both physical theorem contracts and the axiom audit across all eleven Lean modules.

An anonymous download verified the PDF, source ZIP and checksum manifest against the tag. Every source ZIP entry matched the tagged Git tree. [Published release](https://github.com/troytsv/project-lemma/releases/tag/dihedral-two-coset-obstruction-v1.0.0) · [Tagged source](https://github.com/troytsv/project-lemma/tree/dihedral-two-coset-obstruction-v1.0.0/problems/020-dihedral-two-coset-obstruction)

| Asset | SHA-256 |
| --- | --- |
| dihedral-two-coset-obstruction-v1.0.0.pdf | `875b1761a9ec1db9ea8b5250cf38f06e2111c41324ff390f31aa13c204064032` |
| dihedral-two-coset-obstruction-v1.0.0-sources.zip | `e0521d292e7941fa433329658a2e0b729d1383d3d104e98af761f7c82c0f6cef` |
| SHA256SUMS.txt | `3a97fe6877443b2ba4fbe2dc0d067695a593950d62f8f600931f7fcd8df9aae1` |

## Verified public release v2.0.0

*Two-Coset and One-Overlap Obstructions for Dihedral Difference Bases*, version 2.0.0, published 2026-12-12. [Published release](https://github.com/troytsv/project-lemma/releases/tag/dihedral-two-coset-obstruction-v2.0.0) · [Tagged source](https://github.com/troytsv/project-lemma/tree/dihedral-two-coset-obstruction-v2.0.0/problems/020-dihedral-two-coset-obstruction)

All three [hosted verification jobs](https://github.com/troytsv/project-lemma/actions/runs/48895778958/attempts/1) passed at the exact tagged commit [`e86b4f303f26`](https://github.com/troytsv/project-lemma/commit/e86b4f303f268bfc8fb2e3c4f94eb97b6c928f35). The hosted source archive audit covered 97 Lean modules, 17248 kernel declarations and 7 exact contracts. Anonymous downloads matched all three release digests and all 241 source archive members matched the tagged tree.

| Asset | SHA-256 |
| --- | --- |
| dihedral-two-coset-obstruction-v2.0.0.pdf | `874b56f824bdc2fe55465ce24fe7203d16cd533fd6be87c67048290d28e38bd1` |
| dihedral-two-coset-obstruction-v2.0.0-sources.zip | `61a5658e7e38a1372337abd74c45183cf2e78302597fd6d6c71ce916df548193` |
| SHA256SUMS.txt | `8b05fadc2f60b00d39d668f221e458b8c25970ac57334aa58fb8d43a6f845c39` |

## Main proof audit for v2.0.0

The [Problem 020 main workflow](https://github.com/troytsv/project-lemma/actions/runs/48895778958/attempts/1) and the [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/48895799462/attempts/1) passed at `e86b4f303f268bfc8fb2e3c4f94eb97b6c928f35`. The release tag points to that same commit. The [manuscript](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.0/dihedral-two-coset-obstruction-v2.0.0.pdf) is dated 11 December 2026. The GitHub release followed on 12 December.

An earlier Linux replay reached Lean's memory limit. A [single-module measurement](https://github.com/troytsv/project-lemma/actions/runs/48894528438) informed the revised budget. The successful run measured two representative blocks first and reused their checked outputs within that run. It verified the full archive in 59.93 CPU minutes with a peak resident size of 4,365,976 KiB. The [proof audit](https://github.com/troytsv/project-lemma/actions/runs/48895778958/job/150373790230) checked the seven exact statements and their axiom dependencies. Independent human peer review remains pending.
