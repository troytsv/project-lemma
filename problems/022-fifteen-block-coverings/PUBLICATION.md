# Publication record

## Version 1.0.4 · 19 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.4/fifteen-block-coverings-v1.0.4.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.4/fifteen-block-coverings-v1.0.4-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.3)

The four affine lines and the four repeat graphs are now numbered colour figures. Eight tables and appendix equation references connect the constructions to the bounds. The results and Lean proofs are unchanged from v1.0.3.

## Version 1.0.3 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.3/fifteen-block-coverings-v1.0.3.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.3/fifteen-block-coverings-v1.0.3-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.2)

This edition standardizes theorem and proof typography, verification notes and references. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 26 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/575ba75e43916d36d8351cdd93d3e0b84949c671/problems/022-fifteen-block-coverings/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49042114951/attempts/1).

## Previous publication record

## Version 1.0.2 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.2/fifteen-block-coverings-v1.0.2.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.2/fifteen-block-coverings-v1.0.2-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.1)

This edition shortens the closing credit and links the paper to its release. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 26 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/575ba75e43916d36d8351cdd93d3e0b84949c671/problems/022-fifteen-block-coverings/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49042114951/attempts/1).

## Previous publication record

## Version 1.0.1 · 12 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.1/fifteen-block-coverings-v1.0.1.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.1/fifteen-block-coverings-v1.0.1-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.0)

This edition revises the exposition and typography. The mathematical claims are unchanged. The proof inputs match [revision 575ba75e](https://github.com/troytsv/project-lemma/tree/575ba75e43916d36d8351cdd93d3e0b84949c671/problems/022-fifteen-block-coverings/formal) from the [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49042114951/attempts/1). The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare sources and statements and rebuild the manuscript. They reuse the earlier Lean results.

## Earlier record

## Version 1.0.0 · 13 December 2026

GitHub published [Pair Coverings with Fifteen Blocks and the Equality Case on Fifteen Labels](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.0) at 00:01:52 UTC from [`575ba75e4391`](https://github.com/troytsv/project-lemma/commit/575ba75e43916d36d8351cdd93d3e0b84949c671). The [preprint](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.0/fifteen-block-coverings-v1.0.0.pdf) is dated 12 December 2026. It has not undergone independent human peer review.

The [worked example](GUIDE.md) explains why fifteen blocks of capacity 27 cover 90 points and a sixteenth is necessary for 91. The formula is proved for every integer capacity from 27 onward. Theorem 2 classifies all cases of equality for the fractional problem. The [historical comparison](solution/PRIORITY.md) credits de Heer and Muir’s constructions and explains which questions the paper leaves open.

The [verification run](https://github.com/troytsv/project-lemma/actions/runs/49042114951) built all 148 Lean modules from source, checked 3,111 declarations, ran the examples and compiled the manuscript. The hosted proof report matched the source hashes, declaration counts and axiom reports from local verification. Only propositional extensionality, classical choice and quotient soundness were permitted. All 26 [exact statements](Statement.lean) matched, and 43 changes were rejected at the designated comparisons. The [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/49042115093) passed.

The [download record](publication-actions/v1.0.0.github.release/outcome.json) confirms the release assets. The PDF and ZIP matched their checksums, and all 306 files in the ZIP matched the tagged source tree. See [verification instructions](formal/VERIFICATION.md) for reproduction and [the citation](CITATION.cff) for this edition.
