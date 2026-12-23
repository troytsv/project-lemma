# Contributing corrections and independent checks

If you find a mistake or know of an earlier result, please open an issue with the problem number and the theorem or passage you mean. A short counterexample, a proof, or a page reference can be enough. For a failed Lean check, include the toolchain version, platform, command, and first error message. [Open an issue](https://github.com/troytsv/project-lemma/issues)

To reproduce a result, choose the **Article** link in the [research index](problems/README.md). Under **Formal verification** follow the statement and proof links for that edition. Use the pinned toolchain and the instructions in its source archive. Include the release tag and, for a proof failure, the proof revision. For a new construction or dataset, include its source, credits, and license. For a proposed change to a proof, say who reviewed the change and describe any material AI assistance.

## Novelty during research

When a significant conjecture, structural lemma, auxiliary theorem or generalization emerges, check for prior work before committing substantial proof, formalization or search time. Reassess the main objective and significant auxiliary claims at each checkpoint. Extend the last dated search where the claim, evidence or literature has changed. Routine sublemmas can rely on a standard citation or the existing review.

Search equivalent formulations, stronger results, other fields' terminology, historical publications and their citations, recent preprints and AI-assisted discoveries, and formal registries. Compare hypotheses, quantifiers and conclusions in the primary source. Where an existing theorem applies, cite it and record the substitution or reduction. Concentrate new work on the remaining gap.

Keep a short dated note with the claim, closest source and theorem or page, what it implies, inaccessible sources and the resulting research decision. Identify established results, independent rediscoveries and promising original contributions separately. State when historical priority remains uncertain.

## Formal verification for publication

Every original mathematical theorem claimed as an established result in a published Project Lemma paper requires end-to-end verification in Lean. Publish only after a clean build with the pinned Lean toolchain and dependencies, exact theorem contract checks, and a transitive axiom audit. Match the manuscript's statements against the contracts and their definitions, including domains, quantifiers, hypotheses and both directions of each exact result.

The Lean proofs must connect all necessary supporting lemmas and computational exclusions to the principal theorem. An essential published result can be imported or proved within the trusted formal development, with its original source cited. External tools may generate certificates when Lean proves the checker's soundness and connects the accepted certificate to the original problem. Prove the completeness of the checked search domain and the validity of any pruning or symmetry reductions. Replay independent computational checks alongside the Lean proof.

Audit each required theorem against the axiom allowlist `propext`, `Classical.choice`, `Quot.sound`. `sorry`, `admit`, custom mathematical axioms, and native or external shortcuts that add trusted assumptions fail this standard. Any change to the allowed assumptions requires my approval before publication. Keep the reviewed theorem inventory, proof dependency map, clean build and audit commands, and results with the investigation.

Exploratory hypotheses, preliminary arguments, private intermediate results and conventional experiments may remain unformalized during research. Label incomplete claims provisional and publish them as established results only once their proofs are complete. Historical observations, research notes, unsuccessful experiments and routine statements outside the dependencies of a claimed original theorem can remain in prose.

Before selecting a candidate, estimate the work and resources for verifying the complete theorem in Lean. Include the largest unformalized reduction, certificate generation and checking costs, and a plausible fallback. An impractical formal proof route can rule out a candidate even when a conventional computation is inexpensive.
