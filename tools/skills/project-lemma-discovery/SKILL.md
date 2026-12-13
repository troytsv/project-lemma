---
name: project-lemma-discovery
description: Survey, shortlist, probe, and recommend open mathematical problems for Project Lemma. Use for opportunity screening, historical novelty, bounded mathematical experiments and research handoffs before a numbered project is selected.
---

# Project Lemma discovery

**Choose a question we can finish.** Before recommendation compare the strongest unfinished line with the new target. Prefer an overlooked question where a small structural argument, reusable proof or compact certificate gives an advantage. Apply the [compute and competition check](references/rubric.md#compute-and-competition) before allocating work. A high score cannot override missing resources.

Repeat novelty screening when a significant new conjecture, structural lemma, auxiliary theorem or generalization emerges, before a costly probe or formalization. Reassess the main and significant auxiliary objectives at each checkpoint. Update the existing search note and carry its findings into the research handoff. Routine intermediate steps only need proportionate checking. [Source checks](references/sources.md)

Every established original theorem intended for publication needs end-to-end Lean verification. Assess formalization feasibility before shortlisting through the existing verification and resources gates. Estimate the hardest unsupported inference and the cost of proving its soundness and completeness in Lean. A plausible complete proof route matters even when generating a conventional answer is cheap. Exploratory hypotheses and bounded conventional experiments remain eligible as research activities. Carry the required Lean contract, dependencies, likely proof route and stopping condition into the numbered investigation and future research skill.

Work from the Project Lemma repository. Keep the campaign under `discovery/private/` (local and ignored by Git). Use the bundled `scripts/discover.py` and [operating guide](references/operations.md). Reuse the existing SQLite ledger across campaigns. Begin by reading earlier outcomes, deferred items and the latest completed research. The [evaluation rubric](references/rubric.md) sets the gates, score, effort allocation and stopping rules. The [source guide](references/sources.md) gives starting points.

Flag earlier project results the candidate uses, improves or could settle. Check their exact statements before treating a question as open.

At each investigation closeout, reconcile current claims and dependencies. Record the investigation ID, retained inputs, storage use, owners and tested recovery route. Preserve unique evidence, paused work and pinned paths. Cleanup needs separate authorization. Flag a broader project audit after two distinct completed investigations since the last audit or immediately on a shared failure. Count each investigation once across revisions and retries.

| Mode | Deliverable |
| --- | --- |
| Survey | Source snapshot, dated candidate batch, retained exclusions and deduplicated ledger. Record a parameter family once when a single argument would resolve it. |
| Shortlist | Primary statement, current bounds, equivalent formulations, later citations, formal and AI searches, competing groups, independent checker, Lean proof route and cost ceiling. Resolve disagreement before marking the open gate true. |
| Probe | Run bounded, conventional computation or a mathematical reduction. Preserve inputs, code, budgets, time, baseline and exact outcomes. Verify any witness separately. Reassess the scores and record a reason to continue or stop. |
| Recommend | Rank eligible candidates, compare fields and valuable partial outcomes. Generate a standalone handoff for every recommended candidate, explaining why it beats alternatives and when to switch. |

Open that handoff with a short question a reader might ask. Give the best sourced answer so far, its limits and a small example that shows what is still missing. Save useful search terms from the literature, including alternate names for the objects, and link the original question and closest prior results by theorem or page. Carry these into the investigation even if the eventual answer changes.

Keep the seven-factor base out of 100. For eligible candidates, subtract 0.8 × (10 − public competition headroom on a 0–10 scale), floored at zero. Report both numbers. A failed gate always excludes a candidate, even with a base of 100.

An open label or an unsuccessful search cannot certify global priority. Distinguish a sourced historical question from a new question derived during this campaign. Treat a claimed proof, a solved special case, an open family and a missing formalization separately. Keep retrospective evidence out of contemporary estimates.

Use the existing subscription, local computer and freely readable sources. Never spend, submit, publish, register a result, or contact a maintainer as part of ordinary discovery. Keep the public skill portable and the working database, experiment outputs and recommendation files private. End at the handoff. Creating a permanent numbered investigation or beginning a full attempt requires the user's selection.

After a completed investigation, record what actually worked, resources and priority evidence with `feedback`; consult `outcomes` at the next campaign. Maintain the portable instructions, tests and installed copy together. Change rubric weights only after reviewing outcomes across several investigations and recording an explicit rationale and version.
