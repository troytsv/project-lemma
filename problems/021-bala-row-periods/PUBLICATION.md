# Project Lemma 021 research and verification record

## Version 1.0.5 · 28 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/bala-row-periods-v1.0.5/bala-row-periods-v1.0.5.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/bala-row-periods-v1.0.5/bala-row-periods-v1.0.5-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/bala-row-periods-v1.0.4)

Figure 1 marks the five rows in each output block and the ten rows in the coefficient cycle. The table links now lead to the captions above the data. The text clarifies the hypotheses of Lemma 2, the converse and uniqueness in Theorem 5, and the external input to the list of possible periods. The [17 statements](Statement.lean) and [verified proof sources](https://github.com/troytsv/project-lemma/tree/16e53c8d1edf4dfff0e49b8e01ac7f5b000c4c98/problems/021-bala-row-periods/formal) retain the [original Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49047861714/attempts/1).

## Version 1.0.4 · 19 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/bala-row-periods-v1.0.4/bala-row-periods-v1.0.4.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/bala-row-periods-v1.0.4/bala-row-periods-v1.0.4-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/bala-row-periods-v1.0.3)

A period diagram follows the example modulo 25. Numbered tables collect the starting rows, the cancellation test and its lifts, with references to the exact checks. The results and Lean proofs are unchanged from v1.0.3.

## Version 1.0.3 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/bala-row-periods-v1.0.3/bala-row-periods-v1.0.3.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/bala-row-periods-v1.0.3/bala-row-periods-v1.0.3-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/bala-row-periods-v1.0.2)

This edition standardizes theorem and proof typography, verification notes and references. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 17 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/16e53c8d1edf4dfff0e49b8e01ac7f5b000c4c98/problems/021-bala-row-periods/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49047861714/attempts/1).

## Previous publication record

## Version 1.0.2 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/bala-row-periods-v1.0.2/bala-row-periods-v1.0.2.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/bala-row-periods-v1.0.2/bala-row-periods-v1.0.2-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/bala-row-periods-v1.0.1)

This edition shortens the closing credit and links the paper to its release. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 17 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/16e53c8d1edf4dfff0e49b8e01ac7f5b000c4c98/problems/021-bala-row-periods/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49047861714/attempts/1).

## Previous publication record

## Version 1.0.1 · 12 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/bala-row-periods-v1.0.1/bala-row-periods-v1.0.1.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/bala-row-periods-v1.0.1/bala-row-periods-v1.0.1-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/bala-row-periods-v1.0.0)

This edition revises the exposition and typography. The mathematical claims are unchanged. The proof inputs match [revision 16e53c8d](https://github.com/troytsv/project-lemma/tree/16e53c8d1edf4dfff0e49b8e01ac7f5b000c4c98/problems/021-bala-row-periods/formal) from the [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49047861714/attempts/1). The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare sources and statements and rebuild the manuscript. They reuse the earlier Lean results.

## Earlier record

[Version 1.0.0](https://github.com/troytsv/project-lemma/releases/tag/bala-row-periods-v1.0.0) was published on 13 December 2026 UTC from [commit 16e53c8d1edf](https://github.com/troytsv/project-lemma/commit/16e53c8d1edf4dfff0e49b8e01ac7f5b000c4c98). The preprint is dated 12 December 2026. [Manuscript](paper/paper.pdf) · [17 exact statements](Statement.lean) · [Dependency map and replay](formal/VERIFICATION.md).

Theorem 1 classifies the exact output shifts and discarded lengths of the original finite sums. Theorem 3 constructs one common base at each positive power of five for which the output has half the least period of the coefficient pair. Lemma 2 is the local-ring step. Only the unit case uses a five-row comparison. The nonunit case tests sign alternation. The example modulo 79 proves four comparisons insufficient for independent units. Its base restriction leaves the question open for the original spacing family.

Theorem 4 determines when the output period is strictly shorter than the coefficient period at odd prime powers coprime to the base. Theorem 5 shows how to lift this property from a prime by varying the spacing. The rules for a given spacing or modulus and the lift are unconditional. Two further Lean statements classify the attainable shorter lengths as the modulus varies, conditional on the indicated special case of [Grechkoseeva’s Theorem 2](https://arxiv.org/pdf/2504.04729#page=2). The cited result itself is outside the formalization.

The [prior work comparison](PRIORITY.md) records which earlier results give existence, upper bounds or the exact square preperiod. Historical priority remains unresolved.

## Verification and review

Separate AI sessions compared the mathematical statements with the original objects, evaluated finite sums and examined the typeset argument. An independent specification of Theorem 3 was written before seeing its Lean proof. The two-way bridge and checks against changed witnesses, periods and bounds are included. The full application tests are in [checks](checks). The proof does not assume the output of those programs.

The release checks rebuild 27 paper modules, verify 17 exact statements and require rejection of 45 changed statements. The proof audit permits only propositional extensionality, classical choice and quotient soundness. The [workflow](../../.github/workflows/bala-row-periods.yml) checks the extracted Git revision, the paper and the examples. A clean local run on the extracted source at `fcd0d6c32aefbf18d4144b71de2a2bace5a92d29` passed all of these checks. Later edits clarified the verification notes and source comparison. The formal inputs and the paper are unchanged. The [hosted build](https://github.com/troytsv/project-lemma/actions/runs/49047861714) checked all 292 declarations and the [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/49047861641) passed. All 28 input hashes and 92 audit records matched the local verification.

The public PDF, source ZIP and checksum file matched the approved downloads. The hosted and release ZIP files have different container hashes. All 185 member paths and contents agree, with normalized SHA-256 `43971cfb5bd97ec166a8a0456dce89474dca474db3ae497af4bdec1680ada012`. Use the [release checksums](https://github.com/troytsv/project-lemma/releases/download/bala-row-periods-v1.0.0/SHA256SUMS.txt) for the downloadable files.

Use the [TeX source](paper/paper.tex) when copying formulas. Some PDF text extractors lose mathematical operators or the positions of exponents.

Troy Valiyaparampil directed the work. OpenAI Codex sessions developed and tested the mathematics, formalized the proofs, researched sources, checked statements and prepared the paper. The AI sessions shared a model family. No independent human peer review has taken place. Original code and Lean proofs follow the [MIT license](../../LICENSE). The manuscript and documentation follow the [project licensing record](../../LICENSING.md). The dependency sources retain their respective upstream terms.
