# A five-cycle obstruction on thirteen points

[Theorem 1 of Paper 012](https://troytsv.github.io/project-lemma/papers/012/paper.pdf) · [Challenge](Design012Comparator/Challenge.lean) · [Solution](Design012Comparator/Solution.lean) · [Metadata](formalization.yaml)

Take a set of thirteen points and a family of distinct six-element blocks. Suppose each four-set lies in exactly six blocks. No permutation that cycles five points and fixes the other eight preserves this family. The theorem leaves open both the case of two disjoint five-cycles and unrestricted existence.

## Why a single cycle fails

Let F be the eight fixed points. The paper uses inclusion–exclusion to show that at most six blocks lie inside F. Represent each such block by the pair of points it omits from F. For each four-set Q inside F, the six blocks containing Q split into orbits of sizes one and five. A fixed block containing Q must lie in F. Hence the four points in F outside Q span either one or six of the omitted pairs.

Six pairs among four points would leave no pair among the other four points. So every four-set spans one pair. Each pair belongs to fifteen four-sets. This would make the number of four-sets, 70, divisible by 15.

## Lean proof

The Challenge uses only Mathlib. A finite set of finite sets enforces simplicity, and a filter counts the blocks containing each four-set. The condition on the permutation combines a single cycle with support of size five. Invariance is an equivalence for membership under the induced map on blocks.

The [formal proof](Design012/ArbitraryCycle.lean) relabels the points so that the cycle permutes the first five. It [translates containment](Design012/SetIncidence.lean) to bit masks and [derives a contradiction](Design012/Result.lean) from the orbit incidence equations. This computation proves the same exclusion by a different argument from the graph count above.

Run `lake build` here with Lean 4.36.0 and the pinned Mathlib dependencies. The Challenge contains a single intentional exercise. The Solution imports only the nine proof modules needed from [release v1.0.4](https://github.com/troytsv/project-lemma/tree/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/012-simple-four-design/formal) and their upstream dependencies. The port adds module headers, public imports and exposed sections, preserving all definitions and theorem statements. In [PointRotation](Design012/PointRotation.lean), the kernel checks all 8,192 masks in sixteen groups of 512 to limit memory use. Lean verifies that the groups cover every mask. All other proof bodies are unchanged.

## Credit

[McKay and Radziszowski, §6](https://users.cecs.anu.edu.au/~bdm/papers/McKayRadziszowski12_6_6_designs.pdf#page=11) recorded the thirteen-point question. [Kreher, de Caen, Hobart, Kramer and Radziszowski, Theorem A5](https://www.cs.rit.edu/~spr/PUBL/paper21.pdf) excluded order five at the twelve-point parameters. The theorem here concerns a specific cycle type at thirteen points. See the [prior work comparison](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/012-simple-four-design/solution/PRIORITY.md) for the limits of the historical search.

Troy Valiyaparampil directed the investigation. OpenAI Codex developed the argument, finite checks, Lean proof and manuscript and prepared this package. The [MIT license](../../../LICENSE) covers this snapshot. The paper is available under CC BY 4.0.
