# Difference Bases in Dihedral Groups of Prime-Square Rotation Order

A difference basis is a subset $B$ of a group in which every group element can be written as $xy^{-1}$ with $x,y$ in $B$. For an odd prime $p$, a difference basis in the dihedral group of order $2p^2$ needs at least $2p+1$ elements. At order 98 the minimum is exactly 15. At order 242, [Problem 014](../014-dihedral-difference-bases-242/README.md) narrows the minimum to 23 or 24.

Banakh and Gavrylkiv's counting argument would allow $2p$. Equality would tile the cyclic rotation group with two sets of size $p$. A classical factorization argument puts one set in a subgroup coset. The second would then have to realize a cyclic relative difference set ruled out by Hoffman's transversal argument. Seven rotations and eight reflections attain the improved bound at order 98. Priority of the dihedral application remains uncertain. [Source and priority review](solution/PRIORITY.md)

[Manuscript](paper/paper.pdf) · [Lean theorems](formal/Problem007.lean) · [Independent specification](formal/Specification.lean) · [Replay instructions](formal/VERIFICATION.md) · [Publication record](PUBLICATION.md)

**Lean-verified research preprint.** [Version 1.0.0 release](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-v1.0.0)
