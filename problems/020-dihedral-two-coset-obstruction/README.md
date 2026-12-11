# Two-Coset Components in Dihedral Difference Bases

How many symmetries of a regular polygon must you select to write every symmetry as one selected motion times the inverse of another? For a polygon with $p^2$ vertices and an odd prime $p$, at least $2p+1$ motions are needed. This paper tests a way of attaining that lower bound. Group the selected rotation exponents by their remainder modulo $p$. Could they occupy exactly two classes? Ask the same question about the reflection exponents. [Earlier lower bound](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-v1.0.0)

**For every prime $p\ge7$, either choice of component rules out a basis of size $2p+1$ if it occupies exactly two classes.** At $p=5$ there is an 11-motion basis for each choice. The unrestricted question remains open here for the 121-gon and the 169-gon. [Paper](paper/paper.pdf) · [Release and source archive](https://github.com/troytsv/project-lemma/releases/tag/dihedral-two-coset-obstruction-v1.0.0)

The proof uses reflection quotients to count how many points of the other component can lie in each class. The only surviving configurations put one point in each class, with at most one additional point. In one configuration the differences in a required class have the wrong sum. In the other they take at most six distinct values. The class has $p$ values, so even the first case $p=7$ is excluded.

The manuscript gives the two small witnesses. A separate program composes them as permutations. The formal theorem quantifies over the physical rotations and reflections and every split of the available motions. [Lean statements](Statement.lean) · [Verification](formal/VERIFICATION.md) · [Priority review](solution/PRIORITY.md) · [Publication record](PUBLICATION.md)
