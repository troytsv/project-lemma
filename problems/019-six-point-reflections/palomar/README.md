# Sharp Uniform Deletion for Reflections of Six Progression-Free Points

[Challenge](Deletion019Comparator/Challenge.lean) · [Solution](Deletion019Comparator/Solution.lean) · [Source and credit](formalization.yaml) · [Theorem 3](https://github.com/troytsv/project-lemma/releases/download/six-point-reflections-v2.0.4/six-point-reflections-v2.0.4.pdf#page=5)

Let $A$ consist of six integers or six elements of a prime field. Assume that $a+c=2b$ with $a,b,c$ in $A$ implies $a=b$. Write $s(A)$ for the number of distinct values of $2a-b$ over all ordered pairs, including $a=b$.

**If $s(A)\le 27$, some $z\in A$ gives $s(A\setminus\{z\})\le 21$.** Erasing $z$ removes both its row and its column from the reflection table. A value survives if any other pair still produces it.

## Why neither uniform bound can improve

Read the deletion scores in the order of the displayed points.

| Prime | Points | Initial score | Six deletion scores |
| --- | --- | --- | --- |
| 37 | 14, 17, 26, 19, 25, 0 | 27 | 21, 21, 22, 23, 21, 22 |
| 43 | 0, 3, 12, 5, 11, 25 | 28 | 22, 22, 22, 22, 22, 22 |

Modulo 37, erasing only the row of 14 leaves 23 values and erasing only the column leaves 24. Erasing both loses precisely 2, 3, 14, 23, 28 and 36. The value $2\cdot14-17=11$ still occurs as $2\cdot0-26$. No point reduces this score to 20. The example modulo 43 rules out starting from 28 with a target of 21. These two obstructions establish sharpness **uniformly over the primes**. The integer statement here gives the implication only.

## How the proof works

The six diagonal values are distinct from all off-diagonal values, by progression-freeness. For an off-diagonal value represented by $r$ pairs, at most $2r+2$ deletions preserve it. A unique pair survives just four deletions. For $r\ge2$ there are only six deletions in total.

If every deletion scored at least 22, at least 17 off-diagonal values would survive each time. Sum their counts in both orders. The 30 ordered off-diagonal pairs contribute the first term on the right.

$$6\cdot17\le 2\cdot30+2(s(A)-6)\le102.$$

[Equality](Deletion019/Score27.lean) forces score 27, every deletion score 22, twelve single values and nine doubles. The two representations of each double use four distinct points. Each equality $2a-c=2b-d$ links the unordered pair of centres to a disjoint pair with twice its step. There are 18 pair occurrences but only 15 unordered pairs. A pair must recur.

[A repeated pair](Deletion019/UniformPath.lean) yields five possible [normalized forms](Deletion019/NormalizePath.lean). The pair can occur twice as the shorter step, twice as the longer step, or once in each role. In the last case, after a choice of signs, the three steps are proportional to 1, 2 and 4. The proof checks the resulting affine collision equations and rules out every form. [The last step](Deletion019/SharpDeletion.lean) returns to the given set and [the witnesses](Deletion019/ExactContract.lean) settle both optimality statements. The prime case has no lower-bound assumption on the prime.

The [paper](https://github.com/troytsv/project-lemma/releases/download/six-point-reflections-v2.0.4/six-point-reflections-v2.0.4.pdf#page=6) uses a direct line enumeration. Its 1,723 lists and the 665 ordered lists used by Lean are different finite reductions. The formal proof checks coverage as well as the individual cases. No external solver or data download is needed after installing the pinned dependencies.

## Scope and replay

The [six published types](theorem-contracts.json) give both deletion implications, both cutoff equivalences, the two immediate failures and the exact modular examples. This is Theorem 3 of [Paper 019 v2.0.4](https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v2.0.4). The separate minimum and orbit classification in Theorem 1 and the integer classification are outside this package.

With Lean 4.36.0, run these commands in this directory.

    lake exe cache get Mathlib.Tactic Mathlib.Data.Finset.Powerset Mathlib.Algebra.CharP.Basic Mathlib.Algebra.Field.ZMod
    lake build

The standalone Challenge imports Mathlib and deliberately leaves the six proofs as exercises. The Solution imports the complete 37-module proof through [ExactContract](Deletion019/ExactContract.lean). All local proof modules are included. The two interfaces use the same expanded propositions from the [original inventory](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/019-six-point-reflections/formal/theorem-contracts.json).

Troy Valiyaparampil directed the work and requested independent checks. OpenAI Codex developed the arguments, computations, Lean proofs and manuscript and prepared this port. See the [published source comparison](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/019-six-point-reflections/solution/PRIORITY.md) and [verification history](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/019-six-point-reflections/PUBLICATION.md). Historical priority and independent human review remain open. The [MIT license](../../../LICENSE) covers the snapshot. The paper uses CC BY 4.0.
