# Progression Bounds for Dihedral Difference Bases and the Case of Order 242

[Paper 014](https://troytsv.github.io/project-lemma/papers/014/) · [Challenge](Dihedral014Comparator/Challenge.lean) · [Solution](Dihedral014Comparator/Solution.lean) · [Source and credit](formalization.yaml)

A difference basis is a set of group elements whose quotients cover the group. For a polygon, split the selected symmetries into rotations and reflections. Mathlib’s `DihedralGroup n` acts on an $n$-gon and has order $2n$.

## The 121-gon

Theorem 1 puts the unrestricted minimum at **23 or 24**. The lower bound follows from [Paper 007](https://troytsv.github.io/project-lemma/papers/007/). For the upper bound, take the eleven rotations with exponents divisible by eleven and the thirteen reflections with exponents

$$4,22,23,28,31,35,43,57,63,73,79,80,82.$$

[Physical014](Dihedral014/Physical014.lean) supplies a partner for each target symmetry. If the selected rotation exponents are exactly one complete residue class modulo eleven, [Order242](Dihedral014/Order242.lean) proves that 24 is the minimum. **Unrestricted existence at size 23 remains open here.**

With eleven rotations in a coset, twelve reflections would need to occupy all eleven residues. After normalization the reflection exponents are $0,11,1$ and $i+11d_i$ for $2\le i\le10$ with each $0\le d_i<11$. All differences outside the subgroup must occur among those exponents. [Subgroup014](Dihedral014/Subgroup014.lean) reduces the physical problem to this test. For each of the $11^4$ initial digit choices, a bit represents one of the $11^5$ suffixes. The [search](Dihedral014/Search014.lean) intersects the possible suffixes for the 55 required differences up to sign. [NormalizedSearch](Dihedral014/NormalizedSearch.lean) joins 115 kernel-checked blocks to prove every intersection empty.

## How long must a progression be?

Theorem 2 applies to every **integer** $p\ge11$. Suppose a difference basis of size $2p+1$ for the symmetries of a $p^2$-gon has a component of size $a$ inside an $m$-term arithmetic progression with invertible step. Set $h=m-a$. For either component,

$$p\le4h+3\lfloor\sqrt p\rfloor+7.$$

For each positive integer $t$ and $p\ge36t^2$, the formal proof gives $tp\le4th+p$. Dividing gives $h/p\ge(1-1/t)/4$, hence a limit inferior of at least $1/4$ along every such sequence with $p\to\infty$.

The [normalization](Dihedral014/BasisSpan014.lean) turns the selected component into a subset of an interval. The other component supplies the centers of translates covering the cycle. Four centers on too short an arc would leave too few positions for the remaining translates to cover. A range of required differences must therefore span exactly two successive gaps. [Summing the resulting bounds](Dihedral014/Interval014.lean) controls the number of holes.

At order 242, Theorem 3 gives the following necessary conditions for any basis of size 23. The six sizes exhaust what the mixed-pair count permits.

| Component size | 9 | 10 | 11 | 12 | 13 | 14 |
| --- | --- | --- | --- | --- | --- | --- |
| Minimum progression length allowed by the bound | 11 | 12 | 13 | 15 | 18 | 25 |

[SpanResults014](Dihedral014/SpanResults014.lean) proves both the general and finite statements. In the Challenge, `false` selects rotations and `true` selects reflections.

## Replay and credit

Use Lean 4.36.0 and run `lake build` here with the pinned Mathlib dependencies. The Challenge imports only Mathlib. Its ten intentional exercises correspond to all ten [published contracts](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/014-dihedral-difference-bases-242/formal/theorem-contracts.json), including the auxiliary normalized test and its implication for physical bases. The Solution proves them from the bundled sources.

The [released proof](https://github.com/troytsv/project-lemma/tree/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/014-dihedral-difference-bases-242/formal) supplies 138 modules and six earlier modules from 007. The port adds Lean module headers, public imports, two explicit tactic imports and two public embedding definitions, and removes diagnostic axiom prints. Two chains of imports limit simultaneous grid computations. No proof relies on external tables or an external search program.

Banakh and Gavrylkiv established the counting bound. The prime-square improvement is from 007. Earlier ordinary cyclic covers bear on the unrestricted upper bound. The coset restriction and progression statements have separate hypotheses. The [priority review](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/014-dihedral-difference-bases-242/solution/PRIORITY.md) leaves historical priority uncertain. [Paper 020](https://troytsv.github.io/project-lemma/papers/020/) treats later two-coset and one-overlap questions separately.

The snapshot uses the [MIT license](../../../LICENSE). The [article](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-242-v1.0.4) is distributed separately under CC BY 4.0.
