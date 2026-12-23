# Presentation standard

Use [026 v1.0.4](https://github.com/troytsv/project-lemma/releases/tag/interval-chomp-counterexample-v1.0.4) for a computer-assisted proof and [001 v1.0.4](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.4) for a structural argument. [016 v1.0.5](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.5) illustrates a short classification and [019 v2.0.5](https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v2.0.5) a longer finite calculation.

## Before editing

Resolve the most recent published tag for this paper. Start with its source archive, compare the PDF and history with subsequent work on main and preserve intervening corrections. Confirm the version, prior proof inputs and path filters before editing. Keep an editorial branch separate from research changes. Never weaken CI to publish a manuscript.

## Reader gate

Read the final PDF in isolation. Can a specialist (1) state the exact result and hypotheses, (2) explain the thresholds, (3) reconstruct a worked example, (4) interpret each part of the central construction or certificate, (5) explain why the proof covers the full domain, (6) locate the evidence from a printed copy and (7) distinguish the conclusion from what remains unsettled? Fix any failed task. Compare a revision with its predecessor on these tasks. Apply an improvement to other papers only if it helps their readers.

Score each row 2 for pass, 1 for partial or 0 for fail. Aim for 18/18. Require at least 17 with no failures, all seven tasks and the build and proof checks. Explain any partial in the existing review record. A justified omission that serves the argument is a pass. Keep coverage evidence concise.

| Dimension | Pass |
| --- | --- |
| Figures | Show the key operation beside its use, with labelled vector geometry, legible colour and a second cue in print. Check every highlighted step against the definitions. Omit decoration. |
| Data | Number, caption and cite substantive tables, matrices, figures and algorithms. Keep short mathematical displays inline when appropriate. State the convention for reading each array. |
| Thresholds | Define notation before use. Explain what forces a bound, what is a convenient sufficient choice and what is known to be sharp. |
| Example and provenance | Follow one small example across the argument. Explain any search or certificate discovery supported by the record and separate it from the proof. |
| Sources | Check editions, dates, attribution, DOI and arXiv identifiers against sources. Identify prior versions as provenance. Remove placeholders. |
| Standalone PDF | Print the full exact GitHub release URL once in Verification as a working link. Give short paths inside that archive for essential data, checks and guides. |
| Prose | Write for specialists, motivate the main move, and keep proof boundaries clear. Put lengthy mechanical loops in an algorithm or appendix. Retain only necessary qualifications. |
| Related work | Give a dedicated Related work section or short run-in with a precise comparison. Distinguish what is used, what is new and what was known. |
| Closing | Use Concluding remarks to state the consequence, method limits or a genuine next question. Check later work first. Keep short papers short. |

## Delivery gate

Use the [series template](../assets/manuscript.tex). Finish the mathematics before Verification, Contributions and References. Keep the exact title, author, topic and printed keywords in PDF metadata. Test the extracted release sources with a clean LaTeX and bibliography build. Resolve errors, missing glyphs, unresolved citations, references, layout warnings and overfull boxes. Flag any residual exception under 2 pt explicitly. Inspect every page rendered at 150 dpi or better and check diagrams, page transitions, captions, equation numbers, internal destinations and external links. Refresh PDF page and table pointers in companion notes.

Prefer captions above tables and below figures. Let a proof paragraph finish before placing a float that would interrupt it. Check congested labels and edge endpoints in the rendered figure. Resolve DOIs against the work and edition cited. For an unpublished source verify a durable author or institutional link. Check the PDF annotation itself before adding a second link. Verify contribution names against the work credited.

Run `python <skill>/scripts/check_edition.py <paper.pdf> --version X.Y.Z --series NNN --release-tag <tag>` beside the matching source. The automated checks cover the series layout, headings, conventional display references, credit, metadata and the visible and clickable release address. Check custom macros, diagrams, proof scope and reader tasks directly. For a presentation revision preserve every theorem and lemma, compare the formal statements and unchanged proof inputs against the verified revision, and follow the [editorial release checks](release.md#editorial-editions-with-unchanged-proofs). Bump the presentation version and update the existing publication history, citation and release links. Historical tags remain fixed.
