# Progression Bounds for Dihedral Difference Bases and the Case of Order 242

A difference basis is a set of symmetries whose quotients give every symmetry of the polygon. The minimum size of a difference basis for the symmetries of a regular 121-gon is **23 or 24**. An explicit set of 24 symmetries covers the group by quotients. If the rotation exponents form a coset of the order-eleven subgroup, the minimum is **exactly 24**. The existence of an unrestricted 23-element basis remains open.

For every integer $p\ge11$, consider a difference basis of size $2p+1$ at square rotation order $p^2$. If the rotation or reflection exponents fit inside an $m$-term progression with invertible step and their component has size $a$, then

$$4(m-a)\ge p-3\lfloor\sqrt p\rfloor-7.$$

Consequently the proportion $(m-a)/p$ has limit inferior at least $1/4$ along any sequence of such bases with $p\to\infty$. At order 242, an enclosing unit-step progression for a component of size 9, 10, 11, 12, 13 or 14 requires at least 11, 12, 13, 15, 18 or 25 positions respectively. These are necessary bounds.

[Manuscript](paper/paper.pdf) · [Proof source](paper/paper.tex) · [Verification and replay](formal/VERIFICATION.md) · [Theorem contracts](formal/theorem-contracts.json) · [Priority review](solution/PRIORITY.md) · [Publication record](PUBLICATION.md)

Problem 007 supplied the prime-square lower bound and the order-98 construction. The present problem adds an order-242 witness, a complete exclusion in the subgroup-coset class at eleven, and a progression bound for both components at every square rotation order in the stated range. [Earlier paper and proofs](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-v1.0.0)
