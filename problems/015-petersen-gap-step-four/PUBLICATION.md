# Publication record

## Version 1.0.5 · 19 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/petersen-gap-step-four-v1.0.5/petersen-gap-step-four-v1.0.5.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/petersen-gap-step-four-v1.0.5/petersen-gap-step-four-v1.0.5-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-step-four-v1.0.4)

Figure 1 shows how the five-column insertion extends a word from 18 to 23 columns. The tables and a local gap calculation give the finite checks. The results and Lean proofs are unchanged from v1.0.4.

## Version 1.0.4 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/petersen-gap-step-four-v1.0.4/petersen-gap-step-four-v1.0.4.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/petersen-gap-step-four-v1.0.4/petersen-gap-step-four-v1.0.4-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-step-four-v1.0.3)

This edition standardizes theorem and proof typography, verification notes and references. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 5 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/debb65bd08e84fb951c21b0843badb8411fd8162/problems/015-petersen-gap-step-four/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/48892851707/attempts/1).

## Previous publication record

## Version 1.0.3 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/petersen-gap-step-four-v1.0.3/petersen-gap-step-four-v1.0.3.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/petersen-gap-step-four-v1.0.3/petersen-gap-step-four-v1.0.3-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-step-four-v1.0.2)

This edition shortens the closing credit and links the paper to its release. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 5 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/debb65bd08e84fb951c21b0843badb8411fd8162/problems/015-petersen-gap-step-four/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/48892851707/attempts/1).

## Previous publication record

## Version 1.0.2 · 12 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/petersen-gap-step-four-v1.0.2/petersen-gap-step-four-v1.0.2.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/petersen-gap-step-four-v1.0.2/petersen-gap-step-four-v1.0.2-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-step-four-v1.0.1)

This edition revises the exposition and typography. The mathematical claims are unchanged. The proof inputs match [revision debb65bd](https://github.com/troytsv/project-lemma/tree/debb65bd08e84fb951c21b0843badb8411fd8162/problems/015-petersen-gap-step-four/formal) from the [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/48892851707/attempts/1). The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare sources and statements and rebuild the manuscript. They reuse the earlier Lean results.

## Earlier record

## Version 1.0.1 · 11 December 2026

**Editorial revision.** The manuscript illustrates how the base word at order 18 extends to order 23. The scope section links the later [complete classification](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.1) and notes its use of the insertion lemma for step two. The exact step-four result, constant-outer construction and five Lean contracts retain their original statements. [Manuscript](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Citation metadata](CITATION.cff)

All 3 [hosted checks](https://github.com/troytsv/project-lemma/actions/runs/48891964872) passed at [the tagged commit b8f26aa4d1db](https://github.com/troytsv/project-lemma/commit/b8f26aa4d1db626869a475d7628ab7e4e88b241b). The public PDF and source archive matched the manifest and tagged source. [Release](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-step-four-v1.0.1) · [PDF](https://github.com/troytsv/project-lemma/releases/download/petersen-gap-step-four-v1.0.1/petersen-gap-step-four-v1.0.1.pdf) · [Verification record](publication-actions/v1.0.1.github.release/outcome.json)

## Version 1.0.0 · 1 December 2026

*The Gap-Vertex Number of Generalized Petersen Graphs with Inner Step Four*, by Troy Valiyaparampil. The exact value is three at every admissible order. The paper gives a two-string construction and a general insertion lemma for cyclic words. It credits Sundarrajan and Murugan. [Manuscript](https://github.com/troytsv/project-lemma/releases/download/petersen-gap-step-four-v1.0.0/petersen-gap-step-four-v1.0.0.pdf) · [Prior work](solution/PRIORITY.md)

Six Lean modules establish the physical theorem. Five independently stated contracts check the types and transitive axioms. The separate Python checker builds adjacency sets from graph edges, computes neighborhood ranges and checks both endpoints. The tagged archive includes the pinned environment and the three upstream Problem 008 modules used by the proof. [Formal replay](formal/VERIFICATION.md) · [Checker](checks/check_words.py) · [Release](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-step-four-v1.0.0)

## Verified public release

All three [hosted verification jobs](https://github.com/troytsv/project-lemma/actions/runs/46700159155) passed at the tagged commit [`f40d713e9816`](https://github.com/troytsv/project-lemma/commit/f40d713e98166ff42ce9e858b1459314d21f104b). An independent program checked the displayed constructions on the physical graph at 507 orders. A fresh build of the extracted source archive reproduced the manuscript PDF byte for byte and passed all five theorem contracts and axiom audits across six Lean modules.

An anonymous download verified the PDF, source ZIP and checksum manifest against the tag. Every source ZIP entry matched the tagged Git tree. [Published release](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-step-four-v1.0.0) · [Tagged source](https://github.com/troytsv/project-lemma/tree/petersen-gap-step-four-v1.0.0/problems/015-petersen-gap-step-four)

| Asset | SHA-256 |
| --- | --- |
| petersen-gap-step-four-v1.0.0.pdf | `8f23d01065c27d72196fb4039387a7bf5a7e227a5ebc24ad5c63eb7f22eeaee7` |
| petersen-gap-step-four-v1.0.0-sources.zip | `247f3b8be77f346edfb9b6c042b238599dacba5a7b587dee80f9f63ed896937b` |
| SHA256SUMS.txt | `e21bdb796d4c5880967ced2179e9c9e6c89c9077fc1de02e6c2c9d2634d1d857` |
