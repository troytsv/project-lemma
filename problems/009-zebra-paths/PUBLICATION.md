# Publication record

## Version 1.0.0 · 1 December 2026

**Manuscript.** Longest Zebra Paths on Four Exceptional Rectangular Boards, by Troy Valiyaparampil, independent researcher. The manuscript credits prior impossibility results and discloses OpenAI Codex's contributions. [Manuscript](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Citation metadata](CITATION.cff)

**Scope.** The maximum numbers of distinct squares in a single zebra path are 54 on 5×11, 59 on 5×12, 63 on 5×13 and 133 on 15×9. These dimensions were expressly excluded from the 2026 theorem of Yusof, Ong and Wong. Prior work already excludes some full tours, and historical priority of the exact maxima remains undetermined. Independent human peer review is pending. [Priority review](solution/PRIORITY.md)

**Verification.** [All three hosted jobs](https://github.com/troytsv/project-lemma/actions/runs/46601485757) passed at the exact tagged commit. An anonymous audit matched the downloaded assets and checksum manifest to the tag and compared each ZIP entry with the tagged Git tree. The four formal contracts each prove existence at the stated length and impossibility at every greater length. A separate checker tests the displayed paths and strict integer capacity inequalities, including all 200 omissions used in the two one-short arguments. [Replay instructions](formal/VERIFICATION.md) · [Contracts](formal/theorem-contracts.json)

**Reproducibility.** The [tagged source](https://github.com/troytsv/project-lemma/tree/zebra-paths-v1.0.0/problems/009-zebra-paths) and [release assets](https://github.com/troytsv/project-lemma/releases/tag/zebra-paths-v1.0.0) identify the versioned package.
