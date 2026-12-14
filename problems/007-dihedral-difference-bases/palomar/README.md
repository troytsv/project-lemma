# Difference Bases in Dihedral Groups of Prime-Square Rotation Order

[Paper 007](https://troytsv.github.io/project-lemma/papers/007/) · [Challenge](Dihedral007Comparator/Challenge.lean) · [Solution](Dihedral007Comparator/Solution.lean) · [Sources and credit](formalization.yaml)

How many symmetries must we select so that every symmetry can be expressed as one selection times the inverse of another? Such a set is a *difference basis*. For a regular polygon with $p^2$ vertices, where $p$ is an odd prime, Theorem 1 gives a lower bound of $2p+1$. Corollary 2 gives the exact answer **15** for the 49-gon. Mathlib’s `DihedralGroup 49` has 49 rotations and 49 reflections.

## Why equality in the counting bound fails

Suppose we select $a$ rotations and $b$ reflections. Mixed pairs must account for all $p^2$ reflections, so $ab\ge p^2$. The counting argument of [Banakh and Gavrylkiv](https://doi.org/10.22108/ijgt.2017.21612) gives $a+b\ge2p$. If we used only $2p$ elements, the [split](Dihedral007/Split.lean) would give $a=b=p$ and a unique expression for every reflection exponent as a sum from two cyclic sets, after negating the rotation exponents.

A special case of Rédei’s factorization theorem makes one set a subgroup coset. [Tile](Dihedral007/Tile.lean) proves this directly with the cyclotomic polynomial. The other set then contains one representative of each residue modulo $p$. Only this second set can supply rotation differences outside the subgroup. In particular the $p$ consecutive differences of those representatives, taken cyclically in residue order, have to give all residues $1+jp$ for $0\le j<p$. Their sum telescopes to zero, yet those residues sum to $p$ modulo $p^2$ for odd $p$. [Relative](Dihedral007/Relative.lean) and [Obstruction](Dihedral007/Obstruction.lean) formalize Hoffman’s obstruction.

At $p=7$ take rotations with exponents $0,7,14,21,28,35,42$ and reflections with exponents $0,1,2,10,28,34,39,47$. The Lean kernel checks the quotients in [Split](Dihedral007/Split.lean). The [final proof](Dihedral007/Problem007.lean) combines this witness with the uniform lower bound.

## Scope and replay

Banakh and Gavrylkiv’s Table 2 already includes the exact values at orders 18 and 50 and ends at order 80. Paper 007 applies classical obstructions to the dihedral problem and provides the next prime-square example at order 98. Historical priority remains uncertain. [Paper 014](https://troytsv.github.io/project-lemma/papers/014/) studies progression bounds and order 242. [Paper 020](https://troytsv.github.io/project-lemma/papers/020/) studies two-coset and one-overlap obstructions. Neither later development enters this proof.

Run `lake build` here with Lean 4.36.0 and the pinned Mathlib dependencies. The Challenge imports only Mathlib and states both results directly in terms of finite sets and group quotients. Each intentional exercise has a matching theorem in the Solution. The six [released proof files](https://github.com/troytsv/project-lemma/tree/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/007-dihedral-difference-bases/formal) use public imports and exposed definitions here. A diagnostic axiom print was removed. The proof bodies are unchanged.

The snapshot uses the [MIT license](../../../LICENSE). The [article](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-v1.0.3) is distributed separately under CC BY 4.0.
