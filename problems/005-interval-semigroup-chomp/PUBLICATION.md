# Publication record

## Version 1.0.0 · 2 December 2026

The preprint determines the outcomes of the 22 bounded-search entries in García-Marco and Knauer's Table 1. The two contracts for each game check the independently stated verdict and its physical interpretation. Nine games have a specified winning first move for Alice. The other thirteen are second-player wins, with a repeated-window argument covering all openings. The independent exact checker uses the case data to replay the recurrence. Independent human peer review is pending. [Manuscript](paper/paper.pdf) · [Plain-English guide](GUIDE.md) · [Exact contract inventory](formal/theorem-contracts.json)

## Verified public release

All nine [hosted verification jobs](https://github.com/troytsv/project-lemma/actions/runs/46897933072) passed at the exact tagged commit `ff1a59a2eff18458f5f9170772120952574bc8ec`. A fresh replay from the source ZIP passed all 44 independently stated contracts across all 22 games and the independent minimax check. It rejected both altered Lean statements and both corrupted data inputs. The source ZIP rebuilt the manuscript PDF and bibliography byte for byte.

An anonymous audit matched all three assets and the 116 ZIP entries to the tag and checksum manifest. [Release](https://github.com/troytsv/project-lemma/releases/tag/interval-semigroup-chomp-v1.0.0) · [Tagged proof](https://github.com/troytsv/project-lemma/tree/interval-semigroup-chomp-v1.0.0/problems/005-interval-semigroup-chomp/formal) · [Verified action record](publication-actions/v1.0.0.github.release/outcome.json)

| Asset | SHA-256 |
| --- | --- |
| interval-semigroup-chomp-v1.0.0.pdf | `56525d9f4682b174560f28cc31bfaa1a47fc60db2d2aac219948348456d8316b` |
| interval-semigroup-chomp-v1.0.0-sources.zip | `59c78232a92e742457be2629bf25884fdb4a3d025db9d41999eda7179fa61ed7` |
| SHA256SUMS.txt | `e176710c2757b0bc0b0bda8ca224ebd79fce1786f41f01178a0f89520d07023d` |
