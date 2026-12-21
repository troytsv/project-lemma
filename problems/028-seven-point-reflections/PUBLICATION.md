# Verification record for Problem 028

## Version 1.0.0 · 21 December 2026

**Troy Valiyaparampil.** [Reflections and Erasures for Seven Progression-Free Integers](paper/paper.pdf). Project Lemma 028, preprint. [Article](https://troytsv.github.io/project-lemma/papers/028/) · [Citation](CITATION.cff) · [Reader’s guide](README.md) · [Proof and reproduction guide](formal/README.md)

For seven distinct integers containing no nonconstant three-term arithmetic progression, the minimum number of distinct values of $2a-b$ is **33**. Use all ordered pairs, including equal pairs. Erasing a member removes it from both roles.

| Result | Scope |
| --- | --- |
| Theorem 1 | Two families attain 33 up to translation and nonzero integer scaling. Every set outside the family of $P=\{0,1,3,4,9,10,12\}$ admits an erasure that removes at least seven values. Copies of $P$ can lose at most six. |
| Theorem 2 | At the minimum, start at the end with the larger gap. Removing the extreme member and then its neighbour leaves 27 values and then at most 20. Both bounds are sharp. |
| Theorem 3 | Table 2 gives the best one-step guarantee for every nonnegative upper bound on the initial count. For example, if the initial count is at most 38, one can choose a member whose removal leaves at most 30. |

The [source comparison](PRIORITY.md) traces the older examples and six-point results. The paper treats arbitrary diameters on the integers. Historical priority remains open to correction.

### Checks for this edition

The [verification workflow](../../.github/workflows/seven-point-reflections.yml) ran at [`30812d05146a`](https://github.com/troytsv/project-lemma/commit/30812d05146a6f4e7356e2954e2e74c8c767db99). All three jobs [passed](https://github.com/troytsv/project-lemma/actions/runs/50778809289/attempts/1).

* The [integer checks](https://github.com/troytsv/project-lemma/actions/runs/50778809289/job/156699621091) compared two enumerations of the 138 normalized shapes with score at most 36 and excess at least two. All 966 erasure counts agreed. Separate checks covered the bound at 38, the witnesses and the generated proof files.
* The [manuscript build](https://github.com/troytsv/project-lemma/actions/runs/50778809289/job/156700016614) checked the text and bibliography with XeLaTeX and BibTeX. Two PDF readers checked the released eight-page paper against the examples and metadata.
* The [Lean 4.36.0 replay](https://github.com/troytsv/project-lemma/actions/runs/50778809289/job/156702273934) built 184 modules from the source archive, including the six-point input. The audit covered 5,600 kernel declarations. All 31 exact propositions in the [statement sheet](Statement.lean) and [inventory](formal/theorem-contracts.json) matched. The only axioms used were `Classical.choice`, `Quot.sound` and `propext`. All 31 deliberately changed statements were rejected. The intermediate enumeration counts are separate computational evidence.

[Release](https://github.com/troytsv/project-lemma/releases/tag/seven-point-reflections-v1.0.0) · [Tagged source](https://github.com/troytsv/project-lemma/tree/seven-point-reflections-v1.0.0/problems/028-seven-point-reflections) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/seven-point-reflections-v1.0.0/seven-point-reflections-v1.0.0-sources.zip) · [Checksums](https://github.com/troytsv/project-lemma/releases/download/seven-point-reflections-v1.0.0/SHA256SUMS.txt)

The [statement inventory on the release tag](https://github.com/troytsv/project-lemma/actions/runs/50788607955/attempts/1) also passed. The three downloads matched the checked files byte for byte. The [archive comparison](checks/audit_exact_archive.py) matched all 347 files to the tagged revision.

| File | SHA-256 |
| --- | --- |
| Paper | `dd61cedb78e717b877b7ff7fb26c1dbcbcbe26972326b9d4c314fa6c17819b52` |
| Source archive | `039972f74a40e480adb6888a427b9695e3784556410172f791f54cec4885d7b5` |
| Checksum manifest | `2b6ccd9daac830b58da09b6bf04bbd193522d5d60e5658ad2ea3fef943181aed` |

OpenAI Codex performed the mathematical and rendered-page self-review. Both enumeration programs came from the same research session. This preprint has not undergone independent human peer review. See [Contributions, p. 8](paper/paper.pdf#page=8), [AI disclosure](../../AI_DISCLOSURE.md) and [license terms](../../LICENSING.md).
