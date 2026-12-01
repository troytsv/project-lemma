# Problem 003 · Four-point restricted sums

**Lean-verified research preprint.** The clean Lean 4.36.0 build passed all three statement and axiom audits. Independent human peer review is pending. [Version 1.0.0 release](https://github.com/troytsv/project-lemma/releases/tag/four-point-restricted-sums-v1.0.0) [Manuscript](paper/paper.pdf) · [Conventional proof](proof.md) · [Kernel verification](formal/VERIFICATION.md) · [Priority assessment](solution/PRIORITY.md)

Let p be prime, let A and B be subsets of Z/pZ, and put k = |A|. Write A ⊕ B for the set of a+b with a in A, b in B and a ≠ b. The goal is to show that if |B| = 4, k ≥ 7, k+8 ≤ p+1 and |A ⊕ B| = k+2, then |A+B| ≠ p−1.

Li, Long and Liang reduce a hypothetical pair at this boundary to k = p−7, B ⊆ A and an arithmetic-progression-free quartet whose off-diagonal reflections 2b−c all lie outside A. They settle the three-point case. [arXiv:2609.10148v4, §4.2](https://arxiv.org/pdf/2609.10148v4#page=8)

The all-prime proof shows that for every prime p ≥ 17, a four-element set B without a nontrivial three-term arithmetic progression has at least eight different values 2b−c with b,c in B and b ≠ c. The set {0,1,3,11} attains eight modulo 17. A hypothetical critical pair at the upper boundary has room for at most seven such values outside A. The other possible sizes in the conjectured band, and larger B, remain outside this result. [Checked theorem statements](formal/Specification.lean) · [Publication record](PUBLICATION.md)
