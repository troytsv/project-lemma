# Nut Graphs of Order 19n with Two Vertex Orbits and Three Edge Orbits

[Paper 006](https://troytsv.github.io/project-lemma/papers/006/) · [Challenge](Nut006Comparator/Challenge.lean) · [Solution](Nut006Comparator/Solution.lean) · [Sources and credit](formalization.yaml)

For every odd integer n ≥ 3 there exists a nut graph on 19n vertices with two vertex orbits and three orbits on unordered edges. For n = 3 the graph has 57 vertices.

## What is compared

The Challenge imports only Mathlib. It asks for a finite simple graph whose real adjacency kernel consists exactly of the scalar multiples of a vector with every entry nonzero. Each orbit labelling must be onto. Two vertices, or two edges, receive the same label exactly when some automorphism of the graph carries one to the other. This states the existence consequence of Theorem 1 without prescribing how to construct the graph.

## Proof and source

Ksenija Rozman and Primož Šparl give the general [orbital construction, orbit criterion and spectral test](https://doi.org/10.7151/dmgt.2634) in Construction 6, Proposition 7 and Theorem 10. They suggest the use of further nonsingular arc-transitive fibres in §5. The proof here specializes their method to the triangle and the 4-by-4 rook graph. It verifies the resulting graph directly in Lean.

At each position of an odd cycle join all three triangle labels to all sixteen rook labels. Between consecutive positions use the edges of the corresponding fibre. [Geometry](Nut006/Geometry.lean) separates the two layers by degrees 20 and 15 and proves the vertex and edge orbit counts. [Spectrum](Nut006/Spectrum.lean) identifies the kernel generator, which takes values −4 and 1 on the two layers. [Problem006](Nut006/Problem006.lean) assembles the proof and records fifteen orders from [Table 5](https://arxiv.org/html/2508.17842v2#S5.T5). The comparison selects the uniform existence theorem alone. [Conjecture 24](https://doi.org/10.37236/12619) asks about all nonprime orders at least nine. This family covers only part of that range.

## Replay

With Lean 4.36.0 run `lake exe cache get` and `lake build` from this directory. The Challenge contains one intentional `sorry`. The Solution imports all six proof modules and has no proof holes.

Troy Valiyaparampil directed the investigation. OpenAI Codex developed the proof, wrote the formalization, drafted the manuscript and prepared this package. The [release](https://github.com/troytsv/project-lemma/releases/tag/nut-graphs-order-19n-v1.0.4) includes the original checks and manuscript. The [source review](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/006-nut-graphs-order-19n/solution/PRIORITY.md) leaves historical priority undetermined.
