# Contributing corrections and independent checks

A useful review identifies the theorem or manuscript passage, the precise mathematical claim at issue and a proof, counterexample, citation, or reproducible failure. For a Lean failure include the toolchain, platform, first diagnostic and the command that produced it. For an earlier result give a theorem or page number and explain how its hypotheses match this problem.

Use the pinned toolchain and run the certificate and formal checks in the [README](problems/001-mills-number-14/README.md). Keep the covering certificates traceable to their sources. Include the source, attribution and license for additional third-party data. Document any material AI assistance and identify the human contributor who has reviewed the proposed change. The maintainer will review corrections before changing mathematical statements, provenance or release status.

The project welcomes independent verification of the lower bound and references bearing on priority. Scholarly assessment, repository contributions and arXiv endorsement are separate matters.

## Novelty during research

When a significant conjecture, structural lemma, auxiliary theorem or generalization emerges, check for prior work before committing substantial proof, formalization or search time. Reassess the main objective and significant auxiliary claims at each checkpoint. Extend the last dated search where the claim, evidence or literature has changed. Routine sublemmas can rely on a standard citation or the existing review.

Search equivalent formulations, stronger results, other fields' terminology, historical publications and their citations, recent preprints and AI-assisted discoveries, and formal registries. Compare hypotheses, quantifiers and conclusions in the primary source. Where an existing theorem applies, cite it and record the substitution or reduction. Concentrate new work on the remaining gap.

Keep a short dated note with the claim, closest source and theorem or page, what it implies, inaccessible sources and the resulting research decision. Identify established results, independent rediscoveries and promising original contributions separately. State when historical priority remains uncertain. The future Project Lemma research skill should inherit this practice at discovery and at each checkpoint, and pass the record forward to publication.

## Formal verification for publication

Every original mathematical theorem claimed as an established result in a published Project Lemma paper requires end-to-end verification in Lean. Publish only after a clean build with the pinned Lean toolchain and dependencies, exact theorem contract checks, and a transitive axiom audit. Match the manuscript's statements against the contracts and their definitions, including domains, quantifiers, hypotheses and both directions of each exact result.

The Lean proofs must connect all necessary supporting lemmas and computational exclusions to the principal theorem. An essential published result can be imported or proved within the trusted formal development, with its original source cited. External tools may generate certificates when Lean proves the checker's soundness and connects the accepted certificate to the original problem. Prove the completeness of the checked search domain and the validity of any pruning or symmetry reductions. Replay independent computational checks alongside the Lean proof.

Audit each required theorem against the axiom allowlist `propext`, `Classical.choice`, `Quot.sound`. `sorry`, `admit`, custom mathematical axioms, and native or external shortcuts that add trusted assumptions fail this standard. A different trust basis requires explicit owner approval before publication. Keep the reviewed theorem inventory, proof dependency map, clean build and audit commands, and results with the investigation.

Exploratory hypotheses, preliminary arguments, private intermediate results and conventional experiments may remain unformalized during research. Label incomplete claims provisional and hold them at the completed-result publication gate. Historical observations, research notes, unsuccessful experiments and routine statements outside the dependencies of a claimed original theorem can remain in prose.

Before selecting a candidate, estimate the work and resources for verifying the complete theorem in Lean. Include the largest unformalized reduction, certificate generation and checking costs, and a plausible fallback. An impractical formal proof route can rule out a candidate even when a conventional computation is inexpensive. This standard also applies to the future Project Lemma research skill.
