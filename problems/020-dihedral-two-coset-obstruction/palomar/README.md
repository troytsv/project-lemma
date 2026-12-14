# A Two-Coset Obstruction for Dihedral Difference Bases

[Challenge](Dihedral020Comparator/Challenge.lean) · [Solution](Dihedral020Comparator/Solution.lean) · [Theorems 1 and 2 of Paper 020](https://troytsv.github.io/project-lemma/papers/020/) · [Credits and correspondence](formalization.yaml)

A difference basis is a set of symmetries whose quotients cover the whole group. Write the rotations as rˣ and the reflections as srʸ. On a regular p²-gon the exponents are taken modulo p². Reduce the rotation and reflection exponents separately modulo p.

For a prime p ≥ 7 and a difference basis of size 2p + 1, neither set of residues has size two. This holds for every split between rotations and reflections. At p = 5 the following [eleven-element bases](Dihedral020/Five020.lean) show why the prime cutoff matters.

| Two-residue side | Rotation exponents | Reflection exponents | Residues on that side |
| --- | --- | --- | --- |
| Rotations | 0, 24, 20, 14, 10 | 0, 4, 5, 6, 13, 22 | 0, 4 |
| Reflections | 0, 21, 20, 19, 12, 3 | 0, 1, 5, 11, 15 | 0, 1 |

The Challenge uses Mathlib's dihedral group directly. Its parameter counts rotations, so the group at five has 50 elements. The support must equal a pair of distinct residues. This requires both classes to occur. The Solution proves this definition equivalent to the one in the published proof.

## Why two classes fail

[Normalize](Dihedral020/Physical020.lean) the two occupied classes to 0 and 1. Their internal differences miss the class 2. The other component must therefore supply all p differences in that class. Counting mixed pairs [leaves two possibilities](Dihedral020/Profile020.lean) for the other component.

- If every class has one representative, [the sum of successive differences](Dihedral020/Single020.lean) rules out coverage. This is [Hoffman's transversal argument](https://doi.org/10.4153/CJM-1952-026-8), applied after a change of step.
- If one class has two representatives and all others have one, the mixed sums force a common increment away from the double class. Among the chosen representatives the two-step differences have one common value and at most three exceptional values. The extra representative adds at most two more. [Six differences](Dihedral020/Double020.lean) cannot cover the class when p ≥ 7.

[Banakh and Gavrylkiv](https://arxiv.org/abs/1704.02472v2) already give the minimum eleven at order fifty. The examples check the additional residue condition. [Paper 007](https://troytsv.github.io/project-lemma/papers/007/) establishes the lower bound 2p + 1 and supplies the transversal lemma. [Paper 014](https://troytsv.github.io/project-lemma/papers/014/) supplies the component and affine transformations. See the [priority review](https://github.com/troytsv/project-lemma/blob/dihedral-two-coset-obstruction-v2.0.3/problems/020-dihedral-two-coset-obstruction/solution/PRIORITY.md) for the limits of the literature search.

## Scope and replay

This comparison includes the complete proof of the two-coset obstruction and the example at five. It omits the separate one-overlap results, including the enumeration at 31. The obstruction still applies at every prime at least seven, including 31. It leaves the general question of attaining 2p + 1 unrestricted by residue counts open.

Use Lean 4.36.0 and Lake from this directory.

    lake exe cache get Mathlib.Tactic Mathlib.GroupTheory.SpecificGroups.Dihedral Mathlib.Data.Finset.Preimage Mathlib.Algebra.BigOperators.Intervals
    lake build

The Challenge has two deliberate exercises. The Solution imports only the ten proof modules and their dependencies. The [release sources](https://github.com/troytsv/project-lemma/tree/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/020-dihedral-two-coset-obstruction/formal) have been adapted to public modules with qualified imports. BasisSpan014 exposes two embedding definitions and imports Mathlib.Tactic.Abel explicitly.
