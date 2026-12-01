# Publication record

## Version 2.0.0 · 1 December 2026

The formula gives the maximum at every capacity at least 364. All its orders are attainable from capacity six. A quantitative Barker-copy theorem and point replication reduce the least threshold to 48 finite upper-bound tests together with the published covering numbers at capacities five and six. The paper spells out the four progressions and the distinction between the cited small values and the Lean-checked reduction. Independent human peer review is pending. [Current manuscript](paper/paper.pdf) · [Formal verification](formal/VERIFICATION.md)

## Version 1.0.0 · 1 December 2026

*An Exact Eventual Formula for Pair Coverings with Fourteen Blocks*, by Troy Valiyaparampil, determines the eventual maximum number of pair-covered points at each integer block capacity. It gives a construction for every capacity at least 21 and a matching upper bound for all sufficiently large capacities. Four Lean contracts cover the physical maximum, the construction, the uniform Barker-copy implication and the modular inequality. The paper credits the prior slope, extremizer classification and known constructions. Independent human peer review is pending. [Original manuscript](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v1.0.0/fourteen-block-deficits-v1.0.0.pdf) · [Proof and replay](formal/VERIFICATION.md) · [Historical scope](solution/PRIORITY.md)

## Verified public release

All three [hosted verification jobs](https://github.com/troytsv/project-lemma/actions/runs/46755511945) passed at the tagged commit [`c1fa178daf25`](https://github.com/troytsv/project-lemma/commit/c1fa178daf2574e508fd904db66b9d507798fd63). A separate program checked all 9,002 compatible incidence masks and expanded 63 labelled coverings, checking 1,017,363 unordered pairs. A fresh build of the extracted source archive reproduced the manuscript PDF byte for byte and passed all four theorem contracts and axiom audits across twenty-six Lean modules.

An anonymous download verified the PDF, source ZIP and checksum manifest against the tag. Every source ZIP entry matched the tagged Git tree. [Published release](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v1.0.0) · [Tagged source](https://github.com/troytsv/project-lemma/tree/fourteen-block-deficits-v1.0.0/problems/018-fourteen-block-deficits)

| Asset | SHA-256 |
| --- | --- |
| fourteen-block-deficits-v1.0.0.pdf | `1b76575126fc1303504c702c9e2db53455ae2b3cb9237ae5635b8c8f752632c3` |
| fourteen-block-deficits-v1.0.0-sources.zip | `a50ddbe895aaca6ac06a9d5f44df97fc10c1f97ee585f0c5a59df20f4d4c7399` |
| SHA256SUMS.txt | `bd41be4ae8877b750515fbfc295f3cefa3a72056e8cf871fe7f7fa3e5809fbd8` |
