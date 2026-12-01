# Publication record

## Version 1.0.0 · 1 December 2026

**Manuscript.** Difference Bases in Dihedral Groups of Prime-Square Rotation Order, by Troy Valiyaparampil, independent researcher. The manuscript credits Banakh and Gavrylkiv for the counting bound and discloses OpenAI Codex's contributions. [Manuscript](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Citation metadata](CITATION.cff)

**Scope.** Every difference basis in the dihedral group with rotation order p², for an odd prime p, has at least 2p+1 elements. For p=7 a 15-element basis attains the bound. The proof examines equality in the mixed-part counting bound, a cyclic prime-square tiling and a residue-class obstruction for one part. Independent human peer review and historical priority remain open. [Priority review](solution/PRIORITY.md)

**Verification.** [All three hosted jobs](https://github.com/troytsv/project-lemma/actions/runs/46596475114) passed at the exact tag commit. An anonymous audit matched the downloaded assets and checksum manifest to the tag and compared each source ZIP entry with the tagged Git tree. Six Lean modules connect the physical group definition to the lower bound and the verified minimum of 15 at group order 98. The concrete upper witness is checked by Lean's kernel. The separate conventional checker uses permutation composition at the exact finite instance. [Replay instructions](formal/VERIFICATION.md) · [Contracts](formal/theorem-contracts.json)

**Reproducibility.** The [tagged source](https://github.com/troytsv/project-lemma/tree/dihedral-difference-bases-v1.0.0/problems/007-dihedral-difference-bases) and [release assets](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-v1.0.0) identify the versioned package.
