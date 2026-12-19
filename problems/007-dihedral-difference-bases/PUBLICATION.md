# Publication record

## Version 1.0.4 · 19 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/dihedral-difference-bases-v1.0.4/dihedral-difference-bases-v1.0.4.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/dihedral-difference-bases-v1.0.4/dihedral-difference-bases-v1.0.4-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-v1.0.3)

Figure 1 shows the extra reflection at order 98. Table 1 identifies the difference witnesses. The bibliography gives the full source for the exponent bound. The results and Lean proofs are unchanged from v1.0.3.

## Version 1.0.3 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/dihedral-difference-bases-v1.0.3/dihedral-difference-bases-v1.0.3.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/dihedral-difference-bases-v1.0.3/dihedral-difference-bases-v1.0.3-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-v1.0.2)

This edition standardizes theorem and proof typography, verification notes and references. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 2 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/289e0e4540915fdb0b204f813cf97f626695fff9/problems/007-dihedral-difference-bases/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/47983628737/attempts/1).

## Previous publication record

## Version 1.0.2 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/dihedral-difference-bases-v1.0.2/dihedral-difference-bases-v1.0.2.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/dihedral-difference-bases-v1.0.2/dihedral-difference-bases-v1.0.2-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-v1.0.1)

This edition shortens the closing credit and links the paper to its release. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 2 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/289e0e4540915fdb0b204f813cf97f626695fff9/problems/007-dihedral-difference-bases/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/47983628737/attempts/1).

## Previous publication record

## Version 1.0.1 · 12 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/dihedral-difference-bases-v1.0.1/dihedral-difference-bases-v1.0.1.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/dihedral-difference-bases-v1.0.1/dihedral-difference-bases-v1.0.1-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-v1.0.0)

This edition revises the exposition and typography. The mathematical claims are unchanged. The proof inputs match [revision 289e0e45](https://github.com/troytsv/project-lemma/tree/289e0e4540915fdb0b204f813cf97f626695fff9/problems/007-dihedral-difference-bases/formal) from the [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/47983628737/attempts/1). The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare sources and statements and rebuild the manuscript. They reuse the earlier Lean results.

## Earlier record

## Version 1.0.0 · 1 December 2026

**Manuscript.** Difference Bases in Dihedral Groups of Prime-Square Rotation Order, by Troy Valiyaparampil, independent researcher. The manuscript credits Banakh and Gavrylkiv for the counting bound. [Manuscript](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Citation metadata](CITATION.cff)

**Scope.** Every difference basis in the dihedral group with rotation order p², for an odd prime p, has at least 2p+1 elements. For p=7 a 15-element basis attains the bound. The proof examines equality in the mixed-part counting bound, a cyclic prime-square tiling and a residue-class obstruction for one part. Historical priority remains open. [Priority review](solution/PRIORITY.md)

**Verification.** [All three hosted jobs](https://github.com/troytsv/project-lemma/actions/runs/46596475114) passed at the exact tag commit. An anonymous audit matched the downloaded assets and checksum manifest to the tag and compared each source ZIP entry with the tagged Git tree. Six Lean modules connect the physical group definition to the lower bound and the verified minimum of 15 at group order 98. The concrete upper witness is checked by Lean's kernel. The separate conventional checker uses permutation composition at the exact finite instance. [Replay instructions](formal/VERIFICATION.md) · [Contracts](formal/theorem-contracts.json)

**Reproducibility.** The [tagged source](https://github.com/troytsv/project-lemma/tree/dihedral-difference-bases-v1.0.0/problems/007-dihedral-difference-bases) and [release assets](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-v1.0.0) identify the versioned package.
