# Problem 020 publication record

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
