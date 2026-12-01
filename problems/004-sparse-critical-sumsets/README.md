# Sparse Critical Restricted Sumsets in Prime Cyclic Groups

**Lean-verified research preprint.** Independent human peer review is pending. [Version 1.0.0 release](https://github.com/troytsv/project-lemma/releases/tag/sparse-critical-sumsets-v1.0.0)

Let B be a progression-free set of size ℓ ≥ 5 in the integers. The set of all values 2b−c with b,c in B has at least 3ℓ elements. The same bound holds in a prime field when p > 6^(ℓ−1).

For a pair A,B in that field write k = |A| and A ⊕ B for sums a+b with a ≠ b. When k+2ℓ ≤ p+1 and |A ⊕ B| = k+ℓ−2, the ordinary sumset cannot have size p−1. This resolves the upper endpoint in an explicit large-prime range for every ℓ ≥ 5. The full Li–Long–Liang dichotomy remains open in this investigation.

The proof counts overlaps between integer translates and separates the two parity classes. A pigeonhole argument on six intervals per coordinate transfers the integer bound to prime fields. The critical-pair argument shows that the putative endpoint would allow at most 3ℓ−1 reflected values. [Manuscript](paper/paper.pdf) · [Independent statements](formal/Specification.lean) · [Verification](formal/VERIFICATION.md) · [Publication record](PUBLICATION.md)
