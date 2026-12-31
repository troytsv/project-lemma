# Verification record for Paper 044

## Version 1.0.0 · 31 December 2026

Troy Valiyaparampil, [609 rectangles for the fourth Kronecker power of Watson's matrix](paper/paper.pdf). [Citation](CITATION.cff) · [Earlier work](PRIORITY.md) · [Contributions](CREDITS.md)

The [GitHub release](https://github.com/troytsv/project-lemma/releases/tag/watson-fourth-power-v1.0.0) uses [commit 3c2db67fc2e8](https://github.com/troytsv/project-lemma/tree/3c2db67fc2e8f8bd07e607f2f046f387aeaeaefe/problems/044-watson-fourth-power). The [clean build and proof audit](https://github.com/troytsv/project-lemma/actions/runs/52968203463/attempts/1) checked the source ZIP. The [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/52968202985/attempts/1) passed on the same commit. The PDF and source archive matched the files downloaded from the release.

The local check rebuilt all 11 modules from source in Lean 4.36.0. The kernel replay started from the 50 results on the statement sheet. A separate audit checked the axioms of all 495 declarations in the proof modules. Only the standard Lean axioms of propositional extensionality, choice and quotient soundness were allowed.

The [proof driver](formal/replay.py) checked the 50 specified theorem types, rejected 50 changes to those types and verified that 57 direct assignments failed at the intended places. One change tests 608 labels in place of 609. Its rejection concerns the type and leaves the possibility of a 608-label partition open. A separate proof rules out replacing multiplication by addition for every label count. The [source manifest](MANIFEST.sha256) identifies the inputs. The [verification page](https://troytsv.github.io/project-lemma/verification/#paper-044) records the hosted checks for the published edition.

## What the proofs count

The [statement sheet](Statement.lean) numbers the wildcard row by 4 and the columns by the edges $01,02,03,12,13,23$ in that order. A hit records a rectangle containing the given row and column. A valid partition has one hit on each one and no hit on any zero. Requiring a unique hit exactly when the entry is one would leave the possibility of two hits on a zero.

| Result | Where to look | Scope |
| --- | --- | --- |
| Fourth power and all higher powers | [WatsonRect](formal/WatsonRect.lean), `fourth` and `from_four` | At most $609\cdot5^{k-4}$ labels for $k\ge4$. The corresponding factor theorems use ordinary sums of products of binary entries. |
| Fixed status across columns | [WatsonTagged](formal/WatsonTagged.lean) and [WatsonBoxes](formal/WatsonBoxes.lean) | The signed bound applies to words with a permanent status in the boxes containing them. Both permanently active and permanently inactive words count. |
| Restricted minimum | [WatsonFull](formal/WatsonFull.lean), `lower` and `attain` | For $k\ge2$, a full star can include its own center. Each remaining rectangle can serve a single row with zero or at least two wildcards. The price is 609 at four and 2,837 at five. |
| Second construction at four and improvement at five | [WatsonFifth](formal/WatsonFifth.lean), `fixed_fourth` and `fifth` | Grouping the four-letter suffix saves sixteen more labels at five. The resulting 2,821 rectangles fall outside the restricted class. |

The [formal instructions](formal/README.md) identify the additional checks on empty labels, products and the formulation of the allowed row sets. The product bound for a combination of fourth powers, fifth powers and unused coordinates follows by iterating the two-factor product. The named Lean results give the ingredients. The claim about the first failure uses lower bounds of five and 25 as hypotheses. Watson supplies the first and Nishida reports the second. We did not repeat Nishida's computation. The exact binary ranks at three and four remain undetermined here.

## Independent checks

The [entry checks](verification/README.md) expand the printed matrix separately from the proposed rectangles. For each fourth-power rule the program counted 104,976 ones hit once and 705,024 zeros left untouched. It also checked both fifth-power constructions on 24,300,000 positions each. An altered omission set of the correct size and a rectangle covering a zero are among the rejected changes.

A separate Astra reader and Gemini Neon reviewed the mathematics and presentation. This is an AI-assisted preprint without recorded human peer review. [AI disclosure](../../AI_DISCLOSURE.md)
