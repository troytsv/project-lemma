# Eligibility and ranking, version 1

## Compute and competition

Use the existing weights. Before ranking a target as actionable, record the following in its competition, budget, leverage and stop fields.

- Who is working on this exact claim? Check recent papers, preprints, active repositories and formal registries by mathematical equivalence. Date the evidence. No public signal means uncertain competition. Defer a direct race unless a different proof, neglected case or stronger conclusion gives a clear independent payoff.
- What is the smallest test that would change our decision? Measure a realistic difficult case. Estimate CPU time, peak memory, storage and wall time for discovery, independent checking and verification separately, including proof of coverage and one clean replay. Count concurrent workers together. A fast solver alone is insufficient.
- If a credible upper estimate exceeds available no-cost resources, fail the resources gate for the full objective. Try an analytic reduction, reuse a verified lemma or define a valuable smaller milestone with its own budget. Stop when the pilot misses its limit or another group supplies the result.
- Between credible alternatives prefer the lower-cost, less contested one when mathematical value is comparable. An inexpensive exact theorem that enables a new question can beat a crowded flagship target. State what the next researcher can do with the answer. Do not buy compute or rely on speculative future hardware.

## Evidence and scores

Every candidate needs a defined domain, quantifiers and target. A gate passes only with evidence for (1) precision, (2) a credible still-unresolved objective, (3) observable success, (4) an independent verifier, and (5) a plausible route on this computer within a stated budget. A candidate can have valuable partial outcomes while a full result remains difficult. State whether the gate is for the exact problem or for a separately defined milestone. Distinguish dates of original posing from dates of a database observation.

For a theorem intended for publication, the verification gate requires a credible plan for end-to-end Lean verification alongside an independent check. The resources gate includes the cost of formalizing the largest reduction, checking certificates, and proving enumeration completeness, pruning and symmetry where applicable. Consider a bounded kernel-checkable probe when feasibility hinges on a computational reduction or a missing library result. Record the fallback and defer the full target if there is no plausible route. Scope a useful partial milestone separately when its claim can be verified in budget.

For a near-threshold construction problem, a feasible witness just above the target can test every symmetry class of a proposed encoding. Check what the witness survives when the resource limit changes. Estimate the cost of proving that the classes exhaust arbitrary inputs and of checking a refutation on a meaningful branch. Record these costs separately from the time to generate witnesses.

Give each criterion an integer 0–10 and an individual evidence-based reason. Zero means adverse evidence, five means mixed or limited evidence, ten means unusually strong evidence. Unknown competition is uncertain, never a ten. The base score is the sum of score × weight / 10, out of 100.

| Criterion | Weight | Evidence to cite |
|---|---:|---|
| Tractability | 25 | Search size after reduction, positive foothold, explicit blocker |
| Confidence still open | 20 | Original source, later work, synonyms, uncertainty |
| Computational leverage | 15 | A bounded measured experiment that changes the next decision |
| Significance | 15 | Who could use the proof, obstruction, classification or method |
| Independent verification | 10 | Exact theorem contract, credible Lean proof and certificate route, independent arithmetic or replay |
| Existing research leverage | 10 | Name the reusable lemma, code or construction |
| Broader implications | 5 | A distinct consequence, family or transfer with a mechanism |

Competition is an additional decision cost while preserving the seven requested weights. Rate headroom 0–10 from dated public work, benchmark attempts and the project's distinctive route. Deduct 0.8 × (10 − headroom) points from the base score, floored at zero. Always present both. This eight-point maximum is a transparent policy choice, not a fitted effect or probability. Check close rankings without the penalty and with plausible score changes. Repeat high-cost work only with a new distinguishing idea. Private research activity is unknowable.

Aim roughly 60% of effort at overlooked tractable targets, 30% at ambitious extensions and 10% at distinctive high-risk ideas. Apply to time rather than row counts. Treat the budget as flexible. A useful unsuccessful attempt can produce a bound, lemma, complete exclusion or reusable certified method. Define an observable stopping signal before the probe. Preserve failed approaches and compare continued investment with the next best target.
