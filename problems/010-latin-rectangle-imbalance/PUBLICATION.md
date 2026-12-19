# Publication record

## Version 1.0.4 · 19 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/latin-rectangle-imbalance-v1.0.4/latin-rectangle-imbalance-v1.0.4.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/latin-rectangle-imbalance-v1.0.4/latin-rectangle-imbalance-v1.0.4-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-imbalance-v1.0.3)

The order-five example follows the signed sums through the energy calculation. The paper relates the uniform estimate to the later two-row bound and prints the chapter DOI. The results and Lean proofs are unchanged from v1.0.3.

## Version 1.0.3 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/latin-rectangle-imbalance-v1.0.3/latin-rectangle-imbalance-v1.0.3.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/latin-rectangle-imbalance-v1.0.3/latin-rectangle-imbalance-v1.0.3-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-imbalance-v1.0.2)

This edition standardizes theorem and proof typography, verification notes and references. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 2 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/289e0e4540915fdb0b204f813cf97f626695fff9/problems/010-latin-rectangle-imbalance/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/47983628916/attempts/1).

## Previous publication record

## Version 1.0.2 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/latin-rectangle-imbalance-v1.0.2/latin-rectangle-imbalance-v1.0.2.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/latin-rectangle-imbalance-v1.0.2/latin-rectangle-imbalance-v1.0.2-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-imbalance-v1.0.1)

This edition shortens the closing credit and links the paper to its release. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 2 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/289e0e4540915fdb0b204f813cf97f626695fff9/problems/010-latin-rectangle-imbalance/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/47983628916/attempts/1).

## Previous publication record

## Version 1.0.1 · 12 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/latin-rectangle-imbalance-v1.0.1/latin-rectangle-imbalance-v1.0.1.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/latin-rectangle-imbalance-v1.0.1/latin-rectangle-imbalance-v1.0.1-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-imbalance-v1.0.0)

This edition revises the exposition and typography. The mathematical claims are unchanged. The proof inputs match [revision 289e0e45](https://github.com/troytsv/project-lemma/tree/289e0e4540915fdb0b204f813cf97f626695fff9/problems/010-latin-rectangle-imbalance/formal) from the [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/47983628916/attempts/1). The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare sources and statements and rebuild the manuscript. They reuse the earlier Lean results.

## Earlier record

## Version 1.0.0 · 1 December 2026

**Manuscript.** A Uniform Cubic Lower Bound for Latin Rectangle Imbalance, by Troy Valiyaparampil, independent researcher. The manuscript credits Li and Ganesh for the prior asymptotic bounds and TrureTuring for the cut-energy method. [Manuscript](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Citation metadata](CITATION.cff)

**Scope.** For k positive rows and n columns, the unordered-pair imbalance I satisfies 12I ≥ n³ − n − 2kn(n+1). For every fixed k ≥ 1 the limit inferior of the normalized minimum is at least 1/12. The exact two-row constant and sharpness of the common constant remain undetermined here. Historical priority for the quantitative bound remains undetermined. [Priority review](solution/PRIORITY.md)

**Verification.** [All three hosted jobs](https://github.com/troytsv/project-lemma/actions/runs/46602338184) passed at the exact tagged commit. An anonymous audit matched the downloaded assets and checksum manifest to the tag and compared each ZIP entry with the tagged Git tree. Four Lean modules prove the finite inequality and its fixed-row asymptotic consequence. The independent checker reconstructs symbol positions from ordinary rows and checks the finite inequality with integer arithmetic. [Replay instructions](formal/VERIFICATION.md) · [Contracts](formal/theorem-contracts.json)

**Reproducibility.** The [tagged source](https://github.com/troytsv/project-lemma/tree/latin-rectangle-imbalance-v1.0.0/problems/010-latin-rectangle-imbalance) and [release assets](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-imbalance-v1.0.0) identify the versioned package.
