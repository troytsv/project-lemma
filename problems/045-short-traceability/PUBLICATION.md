# Verification record for Paper 045

## Version 1.0.0 · 31 December 2026

Troy Valiyaparampil, [Short traceability codes with one or two extra coordinates](paper/paper.pdf). [Citation](CITATION.cff) · [Earlier work](PRIORITY.md) · [Contributions](CREDITS.md)

The [GitHub release](https://github.com/troytsv/project-lemma/releases/tag/short-traceability-v1.0.0) uses [commit 9ec9d37c37e8](https://github.com/troytsv/project-lemma/tree/9ec9d37c37e8f96ce4514d0026214ea9d9c4b8e0/problems/045-short-traceability). The [clean build and proof audit](https://github.com/troytsv/project-lemma/actions/runs/52970655310/attempts/1) checked the source ZIP. The [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/52970655190/attempts/1) passed on the same commit. The PDF and source archive matched the files downloaded from the release.

The local check rebuilt all 17 modules from source in Lean 4.36.0. The kernel replay started from the 35 results on the statement sheet. A separate audit checked the axioms of all 474 declarations in the proof modules. Only the standard Lean axioms of propositional extensionality, choice and quotient soundness were allowed.

The [proof driver](formal/replay.py) checked the 35 specified theorem types, rejected 35 changes to those types and verified that 13 direct assignments failed at the intended places. The [source manifest](MANIFEST.sha256) identifies the inputs. The [verification page](https://troytsv.github.io/project-lemma/verification/#paper-045) records the hosted checks for the published edition.

## Reading the statements

The [statement sheet](Statement.lean) gives the propositions in full. In [TraceWords](formal/TraceWords.lean) a code is a list of distinct words once the `Nodup` hypothesis is imposed. Every descendant of a nonempty coalition of at most $t$ parents must give each outsider fewer agreements than some parent. A tie between an outsider and the best parent fails this test. A position of a word is marked when another word has the same letter there.

| Result | Names in `ShortTrace` | Scope |
| --- | --- | --- |
| Theorem 1 | `firstShape`, `secondShape` | Both directions assume that each column has a repeated letter. The sufficient directions `firstSuff` and `secondSuff` also hold without that assumption. |
| Theorem 2 | [firstMaximum, secondMaximum, noConstantMaximum](formal/TraceMaxima.lean) | Each result gives an upper bound and a construction. The first length requires $t\ge2$, the second $t\ge3$. Only the maximum forbidding a constant column needs $q\ge2$ in place of $q\ge1$. |
| Corollary 3 | [Sharp.criterion, Sharp.lastException, Sharp.eventual](formal/TraceFinal.lean) | For $t\ge3$ the last alphabet size admitting an unrestricted optimum with no constant column is $t^2$. The size there is $t^2+t-2$. |

The maxima have no repetition premise. A code with more than $q$ words forces a repetition in every column. Smaller sizes are already covered by the bound. At the longer length the proof of the cutoff uses the two proved maxima. No assumption about codes at other lengths enters the result.

## Independent checks

The [direct word checks](verification/examples.py) compare agreement counts on explicit codes. At strength three the ten words on nine letters work. Replacing `10333` by `00333` lets the outsider tie the best parents on `00140`. On ten letters, eleven words fit without a constant column, whereas every twelve-word optimum has one. At strength two the nine ternary words of length four pass all 297 coalition and descendant tests, so the strength restriction at the second length matters.

A separate Astra reader and Gemini Neon reviewed the mathematics and presentation. The [source comparison](PRIORITY.md#limits-of-the-comparison) records limits on access to earlier work. This is an AI-assisted preprint without recorded human peer review. [AI disclosure](../../AI_DISCLOSURE.md)
