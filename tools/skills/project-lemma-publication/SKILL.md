---
name: project-lemma-publication
description: Prepare, publish, audit, or disseminate a numbered Project Lemma mathematical investigation. Use for research releases, proof and citation checks, archive eligibility, or targeted database updates in troytsv/project-lemma.
---

# Project Lemma publication

Require the [presentation standard](references/presentation.md) for every new or revised paper. Start from the latest published tag. Use 026 and 001 as the computer-assisted and structural benchmarks. Check the reader tasks and rendered PDF before release.

Use the [series layout](references/research.md#series-layout) for every new or revised Project Lemma preprint. Require the series title block, header, folio, theorem and proof styles. Finish the mathematics before Verification, a compact Contributions paragraph and References. Run the edition checker with the release tag, inspect the rendered pages and correct any layout or reference defects before publication. Historical releases retain their own formatting.

Maintain the [research companion](references/research.md#research-companion) while preparing the paper.

**Separate the release from work in progress.** Apply the [edition and reader checks](references/release.md#edition-and-reader-checks) to new papers and editorial changes. Keep publication, registry intake and permanent registration distinct. Use the public checkout’s generator and tests for the site. An installed copy may contain only the two landing-page helpers.

Use the [discoverability guide](references/discoverability.md) to turn the research question, checked example and precise answer into a subject entry. Check the full visible abstract, searchable PDF, citation fields and route from the homepage against the exact released edition. Require embedded title, byline, subject and keywords on new editions. Verify the edition date, online date, article links, BibTeX and sitemap against the public checkout. Use its generator, including the [reviewed change date](references/discoverability.md#edition-citations-and-page-dates).

Use the most recent checkpoint's claim-by-claim novelty review when preparing the manuscript. Refresh material changes, new generalizations and unresolved priority questions before costly new work or a public originality claim. [Research and manuscript checks](references/research.md)

Resolve the checkout of `troytsv/project-lemma`, problem directory, version and requested mode. Run bundled Python scripts using their paths relative to **this skill**. Run repository commands from the checkout. Assume no access to earlier chats. Use the problem README, verification evidence, dated policy decisions and `PUBLICATION.md` to reconstruct state. For 001, that Markdown record predates the action-receipt helper and remains authoritative for past actions.

| Mode | What to execute |
| --- | --- |
| **Prepare** | Assemble the investigation locally. Review the proof, replay applicable checks, compile the paper, build candidate assets and update the local index. Leave publishing and contact for their authorized stage. |
| **Publish** | Perform Prepare checks and reconcile the remote. An instruction to publish a named problem authorizes ordinary GitHub commit, push, CI, tagged release and public download verification. Carry out supplementary submissions or notifications only within their own authorization. |
| **Audit** | Read-only. Check a specified version, inspect the action record, independently replay checks in a temporary checkout/output directory and report discrepancies. Keep the original tree and all external services read-only. |
| **Disseminate** | Start from a verified published version. Recheck external eligibility, existing records and correspondence. Perform only authorized outstanding registrations or targeted notifications. |

1. **Identify the result.** Start with [research and manuscript checks](references/research.md). Report mathematical correctness, scope of mechanical verification, historical priority and independent peer review separately. Preserve the actual intellectual contributions. Unknown priority can be disclosed. Unresolved proof, material privacy, rights or reproducibility defects block publication.
2. **Run the mandatory Lean publication gate.** Every original theorem stated as established in the manuscript requires end-to-end Lean verification. Use the [formal gate instructions](references/research.md#mandatory-lean-publication-gate) and independently compare the contracts and definitions to the manuscript. Any unresolved theorem, failed audit, missing check or incomplete dependency is a release blocker. Label incomplete claims provisional. Prepare may still assemble a clearly labeled local review package.
3. **Prepare or audit the artifacts.** [Read the typeset manuscript](references/research.md#read-the-typeset-manuscript) during Prepare and after substantive revisions. Follow [GitHub and recovery procedures](references/release.md). Use the existing per-problem commands. `scripts/audit_release.py` checks the public assets against the tagged Git tree and named workflow at the same commit. Inspect the report and actual theorem contracts.
4. **Route final results.** At each mathematical closeout, submit eligible, authorized results to Palomar and appropriate subject venues under the [platform procedure](references/platforms.md#palomar-preparation). Check related entries, priority, licenses, authorship and each venue's current rules. If a prerequisite is missing, record the actual gap and next action. Preserve the exact approval boundary for intake and for permanent registration. Continue publication independently of venue waits. A DOI is optional.
5. **Follow through.** Use [release and delivery receipts](references/release.md#release-evidence-after-publication). Track unfinished jobs separately by owner and exact revision. Check outcomes, repair failures and verify live delivery. An unresolved external decision stays open. Spend nothing. The skill supplies no authorization of its own.

For public guides, indexes and release histories, follow [Writing for public readers](references/release.md#writing-for-public-readers).

For every release or revision [check related papers](references/release.md#related-papers) before freezing and verify the affected links after deployment. Refresh the [public landing pages](references/release.md#public-landing-pages) from verified public releases and check both live pages. For an authorized editorial series release, follow the [proof reuse rules](references/release.md#editorial-editions-with-unchanged-proofs).

After a completed publication, record operational lessons in the problem history. Apply reusable fixes to the portable source under `tools/skills/project-lemma-publication/`, test in a disposable checkout, update its [changelog](CHANGELOG.md), and synchronize the installed copy. Journal or arXiv submissions, paid options, affiliations and broad outreach are outside ordinary GitHub publication.

Examples: `$project-lemma-publication Prepare Problem 002`, `$project-lemma-publication Publish Problem 002 to GitHub`, `$project-lemma-publication Audit Problem 001`, `$project-lemma-publication Disseminate Problem 002: notify the specified database once`.
