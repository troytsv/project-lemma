# Problem 002 publication record

**Pair Coverings at Ratio 3/10: The Exact Value of C(40, 12, 2)**

## GitHub release v2.0.0 · 1 December 2026

The release contains the paper, source archive, checksums, and verification data. The public tag resolves to `b2a7095513f6a0a539264e7745b04f254dc306a2`. An anonymous download audit matched all five asset sizes and SHA-256 digests. The ZIP source audit matched 710 files to the tagged tree and verified the manuscript PDF. [Release assets](https://github.com/troytsv/project-lemma/releases/tag/cover-40-12-2-v2.0.0) · [Tagged source](https://github.com/troytsv/project-lemma/tree/cover-40-12-2-v2.0.0)

The original named GitHub workflow was interrupted three times in its Lean support job, after 75, 112, and 75 of the 358 support modules. Its final theorem gate did not run. A supplemental hosted run completed the checks on the exact tagged proof sources. The supplemental controller used a separate commit, `fa6ee2d1dbdfb22e9fec5d6a9b4caffe6acfdb07`. [Original workflow](https://github.com/troytsv/project-lemma/actions/runs/46578930653) · [Completed hosted replay](https://github.com/troytsv/project-lemma/actions/runs/46665682010)

The final hosted gate checked the exact source revision, pinned Lean toolchain and library artifacts, source and binary digests, and predecessor receipts for every shard. Across the replays, it joined 358 support modules, 2,437 layout modules, and four gate modules. All 42 theorem contracts and their axiom checks passed. The receipt records provider workflows, successful job IDs, archive and receipt digests, and sealed asset checks. [Hosted verification and publication receipt](hosted-exact-source-receipt.json)

**Local review v2.0.0, 30 November 2026.** Lean 4.36.0 verifies that fifteen indexed blocks of capacity twelve cannot cover all pairs on forty points. All 42 theorem contracts passed the local statement and axiom audit, including the exact value sixteen, the full ratio family and the scaled bipartite theorem. The independent conventional replay passed all ten commands. [Manuscript](paper/paper.pdf) · [Unconditional Lean proof](formal/Problem002.lean) · [Reproduction](formal/VERIFICATION.md) · [Historical priority review](solution/PRIORITY.md)

The frozen clean build at commit `98570b1772414fb1d5a28d41e04a408affd82d60` rebuilt 2,790 Lean modules and passed its 39-contract gate. The empty-start run resumed after 1,161 modules using its own hash-checked receipts. Its elapsed wall time includes the interruption. A separate replay of the frozen source archive reused those checked modules and passed all 42 contracts, including the three original-frame additions. The local review package supplies `principal-gate.log`, `full-gate.log`, `archive-audit.json`, `archive-gate.log` and `conventional-replay.log`. A separate local closure receipt records the audit and verification of the final editorial archive.

## Earlier proof stages

The first local versions contained a conventional proof of the exact value and a partial Lean proof. The later versions completed the fifteen-block exclusion and its consequences for the full ratio family. The dated record preserves the individual case counts, certificates, timings, and archive hashes at each stage. [Version history at the release commit](https://github.com/troytsv/project-lemma/blob/cover-40-12-2-v2.0.0/problems/002-cover-40-12-2/PUBLICATION.md) · [Proof map](solution/README.md) · [Final audit](formal/FINAL-AUDIT.md)
